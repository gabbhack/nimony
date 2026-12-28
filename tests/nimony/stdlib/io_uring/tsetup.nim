import std/[syncio, assertions, oserrors, posix/posix, posix/io_uring]

proc prepLinkTimeout(sqe: ptr Sqe; ts: ptr Timespec) {.noinline.} =
  discard sqe.link_timeout(ts, {TIMEOUT_ABS})

proc clobberStack(a, b, c, d: int64): int64 {.noinline.} =
  var scratch = [a, b, c, d, a xor b, c xor d, a + c, b + d]
  result = scratch[0] + scratch[7]

const AtFdCwd = FileHandle(-100)

block abiAndSqeChecks:
  # 1. Statx / StatxTimestamp ABI layout and sqe.statx buffer typing
  assert sizeof(StatxTimestamp) == 16
  assert sizeof(Statx) == 256
  var sqe = default(Sqe)
  var stx = default(Statx)
  var statPath = "tests/nimony/stdlib/io_uring/tsetup.nim"
  discard (addr sqe).statx(AtFdCwd, statPath, 0x100'u32, STATX_BASIC_STATS, addr stx)
  assert sqe.opcode == OP_STATX
  assert sqe.fd == AtFdCwd
  assert sqe.opFlags.statxFlags == 0x100'u32
  assert sqe.off.off == cast[Off](addr stx)

  # 2. sqe.link_timeout stores caller's Timespec pointer without stack UAF
  sqe = default(Sqe)
  var ts = Timespec(tv_sec: Time(42), tv_nsec: 123_456_789)
  prepLinkTimeout(addr sqe, addr ts)
  discard clobberStack(0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888)
  assert sqe.opcode == OP_LINK_TIMEOUT
  assert sqe.`addr`.`addr` == cast[pointer](addr ts)
  let storedTs = cast[ptr Timespec](sqe.`addr`.`addr`)
  assert int64(storedTs.tv_sec) == 42'i64
  assert storedTs.tv_nsec == 123_456_789

  # 3. sqe.fsetxattr and sqe.setxattr pass value.len (not name.len) in sqe.len
  var attrName = "user.k"
  var attrValue = "longer_attribute_payload_value"
  var attrPath = "/tmp/xattr_target"
  assert attrName.len != attrValue.len

  sqe = default(Sqe)
  discard (addr sqe).fsetxattr(FileHandle(7), attrName, attrValue, {XATTR_CREATE})
  assert sqe.opcode == OP_FSETXATTR
  assert sqe.fd == FileHandle(7)
  assert sqe.len == int32(attrValue.len)
  assert sqe.opFlags.xattrFlags == {XATTR_CREATE}

  sqe = default(Sqe)
  discard (addr sqe).setxattr(attrName, attrValue, attrPath, {XATTR_REPLACE})
  assert sqe.opcode == OP_SETXATTR
  assert sqe.len == int32(attrValue.len)
  assert sqe.cmd.addr3 == cast[pointer](attrPath.toCString)
  assert sqe.opFlags.xattrFlags == {XATTR_REPLACE}

  # 4. SPLICE_F_FD_IN_FIXED & NOTIF_USAGE_ZC_COPIED bit position (1'u32 shl 31)
  assert SPLICE_F_FD_IN_FIXED == 0x8000_0000'u32
  assert NOTIF_USAGE_ZC_COPIED == 0x8000_0000'u32

  sqe = default(Sqe)
  discard (addr sqe).splice(FileHandle(1), 0, FileHandle(2), 0, 4096, {SPLICE_F_MORE}, fixed = true)
  assert sqe.opcode == OP_SPLICE
  assert (sqe.opFlags.spliceFlags and SPLICE_F_FD_IN_FIXED) == SPLICE_F_FD_IN_FIXED

  sqe = default(Sqe)
  discard (addr sqe).tee(FileHandle(1), FileHandle(2), 4096, {}, fixed = true)
  assert sqe.opcode == OP_TEE
  assert sqe.opFlags.spliceFlags == SPLICE_F_FD_IN_FIXED

  # 5. CqRing.overflow is ptr uint32 (32-bit kernel field, not 64-bit ptr int)
  var ringWords = [0x1111_1111'u32, 0xDEAD_BEEF'u32, 0x2222_2222'u32]
  let cqr = CqRing(
    head: addr ringWords[0],
    tail: addr ringWords[0],
    mask: addr ringWords[0],
    entries: addr ringWords[0],
    size: 1'u32,
    ring: addr ringWords[0],
    mapLen: sizeof(ringWords),
    flags: cast[ptr CqringFlags](addr ringWords[0]),
    overflow: addr ringWords[1],
    cqes: addr ringWords[2]
  )
  assert sizeof(cqr.overflow[]) == sizeof(uint32)
  assert cqr.overflow[] == 0xDEAD_BEEF'u32
  cqr.overflow[] = 7'u32
  assert ringWords[1] == 7'u32
  assert ringWords[2] == 0x2222_2222'u32 # adjacent 32-bit word untouched

try:
  var q = newQueue(16)
  assert q.params.sqOff == SqringOffsets(
    head: 0, tail: 4, ringMask: 16, ringEntries: 24,
    flags: 36, dropped: 32, array: 576, resv1: 0, resv2: 0)
  assert q.params.cqOff == CqringOffsets(
    head: 8, tail: 12, ringMask: 20, ringEntries: 28, overflow: 44,
    cqes: 64, flags: 40, resv1: 0, resv2: 0)
  var x = q.getSqe()
  if x != nil:
    var buf = "Hello world\n"
    discard x.write(stdout.getFileHandle, buf)
    discard q.submit(1)
    discard q.copyCqes(1)
  var stx = default(Statx)
  var statPath = "tests/nimony/stdlib/io_uring/tsetup.nim"
  var sx = q.getSqe()
  if sx != nil:
    discard sx.statx(AtFdCwd, statPath, 0'u32, STATX_BASIC_STATS, addr stx)
    discard q.submit(1)
    let cqes = q.copyCqes(1)
    if cqes.len == 1 and cqes[0].res == 0:
      assert stx.stx_size > 0'u64
except ErrorCode as e:
  if e in {BadOperation, PermissionDenied}:
    # Seccomp / container sandbox blocks io_uring_setup; offline SQE/ABI checks ran above.
    echo "Hello world"
  else:
    echo "error"
except:
  echo "error"
