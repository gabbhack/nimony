import std/assertions
import std/bitops

# --- bitand / bitor / bitxor / bitnot ---
assert bitand(0b1100'u8, 0b1010'u8) == 0b1000'u8
assert bitor(0b1100'u8, 0b1010'u8) == 0b1110'u8
assert bitxor(0b1100'u8, 0b1010'u8) == 0b0110'u8
assert bitnot(0b0000_1111'u8) == 0b1111_0000'u8
assert bitand(0xF0F0'u16, 0x0FF0'u16) == 0x00F0'u16

# --- countSetBits / popcount / parityBits ---
assert countSetBits(0'u32) == 0
assert countSetBits(0b1011'u8) == 3
assert countSetBits(0xFFFF_FFFF'u32) == 32
assert countSetBits(0xFFFF_FFFF_FFFF_FFFF'u64) == 64
assert popcount(0b1011'u8) == 3
assert parityBits(0b1011'u8) == 1          # 3 set bits -> odd
assert parityBits(0b0011'u8) == 0          # 2 set bits -> even
assert parityBits(0'u64) == 0

# --- firstSetBit (1-based index of least-significant set bit) ---
assert firstSetBit(0'u8) == 0              # defined: 0 when input is 0
assert firstSetBit(0b0001'u8) == 1
assert firstSetBit(0b1000'u8) == 4
assert firstSetBit(0x8000_0000'u32) == 32
assert firstSetBit(0x8000_0000_0000_0000'u64) == 64

# --- trailingZeroBits / leadingZeroBits ---
assert trailingZeroBits(0b1000'u8) == 3
assert trailingZeroBits(0'u32) == 32       # defined: width when input is 0
assert trailingZeroBits(0'u64) == 64
assert leadingZeroBits(0x0000_0001'u32) == 31
assert leadingZeroBits(0x8000_0000'u32) == 0
assert leadingZeroBits(0'u32) == 32        # defined: width when input is 0
assert leadingZeroBits(0x0000_0001'u8) == 7

# --- rotateLeftBits / rotateRightBits ---
assert rotateLeftBits(0b0001_0000'u8, 3) == 0b1000_0000'u8
assert rotateLeftBits(0b1000_0000'u8, 1) == 0b0000_0001'u8   # wraps around
assert rotateRightBits(0b0000_0001'u8, 1) == 0b1000_0000'u8
assert rotateLeftBits(0x0000_0001'u32, 32) == 0x0000_0001'u32  # full turn = identity
assert rotateRightBits(0x1234_5678'u32, 0) == 0x1234_5678'u32

# --- setBit / clearBit / flipBit / testBit ---
var v = 0'u8
setBit(v, 0); assert v == 0b0000_0001'u8
setBit(v, 3); assert v == 0b0000_1001'u8
assert testBit(v, 3) == true
assert testBit(v, 2) == false
clearBit(v, 0); assert v == 0b0000_1000'u8
flipBit(v, 3); assert v == 0'u8
flipBit(v, 5); assert v == 0b0010_0000'u8

# --- Exhaustive / multi-width tests for countSetBits, trailingZeroBits, leadingZeroBits, firstSetBit ---
block:
  # Exhaustive uint8 (all 256 values)
  assert trailingZeroBits(0'u8) == 8
  assert leadingZeroBits(0'u8) == 8
  assert firstSetBit(0'u8) == 0
  assert countSetBits(0'u8) == 0
  for val in 1 .. 255:
    let x = uint8(val)
    var refPop = 0
    var refCtz = -1
    var refClz = 8
    for bit in 0 ..< 8:
      if (val and (1 shl bit)) != 0:
        inc refPop
        if refCtz < 0: refCtz = bit
        refClz = 7 - bit
    assert countSetBits(x) == refPop
    assert trailingZeroBits(x) == refCtz
    assert leadingZeroBits(x) == refClz
    assert firstSetBit(x) == refCtz + 1

block:
  # uint16: 0, all 16 bit positions, prefixes, max
  assert countSetBits(0'u16) == 0
  assert trailingZeroBits(0'u16) == 16
  assert leadingZeroBits(0'u16) == 16
  assert firstSetBit(0'u16) == 0
  assert countSetBits(0xFFFF'u16) == 16
  assert trailingZeroBits(0xFFFF'u16) == 0
  assert leadingZeroBits(0xFFFF'u16) == 0
  assert firstSetBit(0xFFFF'u16) == 1
  for bit in 0 ..< 16:
    let x = 1'u16 shl bit
    assert countSetBits(x) == 1
    assert trailingZeroBits(x) == bit
    assert leadingZeroBits(x) == 15 - bit
    assert firstSetBit(x) == bit + 1
    let hi = x or 0x8000'u16
    assert trailingZeroBits(hi) == bit
    assert leadingZeroBits(hi) == 0
    assert firstSetBit(hi) == bit + 1

block:
  # uint32: 0, all 32 bit positions, max
  assert countSetBits(0'u32) == 0
  assert trailingZeroBits(0'u32) == 32
  assert leadingZeroBits(0'u32) == 32
  assert firstSetBit(0'u32) == 0
  assert countSetBits(0xFFFF_FFFF'u32) == 32
  for bit in 0 ..< 32:
    let x = 1'u32 shl bit
    assert countSetBits(x) == 1
    assert trailingZeroBits(x) == bit
    assert leadingZeroBits(x) == 31 - bit
    assert firstSetBit(x) == bit + 1
    let mask = x or 0x8000_0000'u32
    assert trailingZeroBits(mask) == bit
    assert leadingZeroBits(mask) == 0
    assert firstSetBit(mask) == bit + 1

block:
  # uint64: 0, all 64 bit positions, max
  assert countSetBits(0'u64) == 0
  assert trailingZeroBits(0'u64) == 64
  assert leadingZeroBits(0'u64) == 64
  assert firstSetBit(0'u64) == 0
  assert countSetBits(0xFFFF_FFFF_FFFF_FFFF'u64) == 64
  for bit in 0 ..< 64:
    let x = 1'u64 shl bit
    assert countSetBits(x) == 1
    assert trailingZeroBits(x) == bit
    assert leadingZeroBits(x) == 63 - bit
    assert firstSetBit(x) == bit + 1
    let mask = x or (1'u64 shl 63)
    assert trailingZeroBits(mask) == bit
    assert leadingZeroBits(mask) == 0
    assert firstSetBit(mask) == bit + 1

block:
  # uint: 0 and all bit positions
  const w = sizeof(uint) * 8
  assert countSetBits(0'u) == 0
  assert trailingZeroBits(0'u) == w
  assert leadingZeroBits(0'u) == w
  assert firstSetBit(0'u) == 0
  for bit in 0 ..< w:
    let x = 1'u shl bit
    assert countSetBits(x) == 1
    assert trailingZeroBits(x) == bit
    assert leadingZeroBits(x) == w - 1 - bit
    assert firstSetBit(x) == bit + 1

# Custom BitInteger type exercises the generic fallback path.
type MyBits = distinct uint32
func `and`(x, y: MyBits): MyBits {.inline.} = MyBits(uint32(x) and uint32(y))
func `or`(x, y: MyBits): MyBits {.inline.} = MyBits(uint32(x) or uint32(y))
func `xor`(x, y: MyBits): MyBits {.inline.} = MyBits(uint32(x) xor uint32(y))
func `not`(x: MyBits): MyBits {.inline.} = MyBits(not uint32(x))
func `shl`(x: MyBits, y: int): MyBits {.inline.} = MyBits(uint32(x) shl y)
func `shr`(x: MyBits, y: int): MyBits {.inline.} = MyBits(uint32(x) shr y)
func `-`(x, y: MyBits): MyBits {.inline.} = MyBits(uint32(x) - uint32(y))
func `==`(x, y: MyBits): bool {.inline.} = uint32(x) == uint32(y)

block:
  assert countSetBits(MyBits(0'u32)) == 0
  assert countSetBits(MyBits(0b10110'u32)) == 3
  assert trailingZeroBits(MyBits(0'u32)) == 32
  assert trailingZeroBits(MyBits(0x0010_0000'u32)) == 20
  assert leadingZeroBits(MyBits(0'u32)) == 32
  assert leadingZeroBits(MyBits(0x0010_0000'u32)) == 11
  assert firstSetBit(MyBits(0'u32)) == 0
  assert firstSetBit(MyBits(0x0010_0000'u32)) == 21

# --- CTFE (compile-time) folding of bitops ---
func ctfeBitopsCheck(): bool =
  # uint8: 0, 1, MSB, mid-bit
  if countSetBits(0'u8) != 0 or trailingZeroBits(0'u8) != 8 or
      leadingZeroBits(0'u8) != 8 or firstSetBit(0'u8) != 0: return false
  if countSetBits(1'u8) != 1 or trailingZeroBits(1'u8) != 0 or
      leadingZeroBits(1'u8) != 7 or firstSetBit(1'u8) != 1: return false
  if countSetBits(0x80'u8) != 1 or trailingZeroBits(0x80'u8) != 7 or
      leadingZeroBits(0x80'u8) != 0 or firstSetBit(0x80'u8) != 8: return false
  if countSetBits(0b0010_1000'u8) != 2 or trailingZeroBits(0b0010_1000'u8) != 3 or
      leadingZeroBits(0b0010_1000'u8) != 2 or firstSetBit(0b0010_1000'u8) != 4: return false

  # uint16: 0, 1, MSB, mid-bit
  if countSetBits(0'u16) != 0 or trailingZeroBits(0'u16) != 16 or
      leadingZeroBits(0'u16) != 16 or firstSetBit(0'u16) != 0: return false
  if countSetBits(1'u16) != 1 or trailingZeroBits(1'u16) != 0 or
      leadingZeroBits(1'u16) != 15 or firstSetBit(1'u16) != 1: return false
  if countSetBits(0x8000'u16) != 1 or trailingZeroBits(0x8000'u16) != 15 or
      leadingZeroBits(0x8000'u16) != 0 or firstSetBit(0x8000'u16) != 16: return false
  if countSetBits(0x0140'u16) != 2 or trailingZeroBits(0x0140'u16) != 6 or
      leadingZeroBits(0x0140'u16) != 7 or firstSetBit(0x0140'u16) != 7: return false

  # uint32: 0, 1, MSB, mid-bit
  if countSetBits(0'u32) != 0 or trailingZeroBits(0'u32) != 32 or
      leadingZeroBits(0'u32) != 32 or firstSetBit(0'u32) != 0: return false
  if countSetBits(1'u32) != 1 or trailingZeroBits(1'u32) != 0 or
      leadingZeroBits(1'u32) != 31 or firstSetBit(1'u32) != 1: return false
  if countSetBits(0x8000_0000'u32) != 1 or trailingZeroBits(0x8000_0000'u32) != 31 or
      leadingZeroBits(0x8000_0000'u32) != 0 or firstSetBit(0x8000_0000'u32) != 32: return false
  if countSetBits(0x0010_0400'u32) != 2 or trailingZeroBits(0x0010_0400'u32) != 10 or
      leadingZeroBits(0x0010_0400'u32) != 11 or firstSetBit(0x0010_0400'u32) != 11: return false

  # uint64: 0, 1, MSB, mid-bit
  if countSetBits(0'u64) != 0 or trailingZeroBits(0'u64) != 64 or
      leadingZeroBits(0'u64) != 64 or firstSetBit(0'u64) != 0: return false
  if countSetBits(1'u64) != 1 or trailingZeroBits(1'u64) != 0 or
      leadingZeroBits(1'u64) != 63 or firstSetBit(1'u64) != 1: return false
  if countSetBits(0x8000_0000_0000_0000'u64) != 1 or
      trailingZeroBits(0x8000_0000_0000_0000'u64) != 63 or
      leadingZeroBits(0x8000_0000_0000_0000'u64) != 0 or
      firstSetBit(0x8000_0000_0000_0000'u64) != 64: return false
  if countSetBits(0x0001_0000_0000_0200'u64) != 2 or
      trailingZeroBits(0x0001_0000_0000_0200'u64) != 9 or
      leadingZeroBits(0x0001_0000_0000_0200'u64) != 15 or
      firstSetBit(0x0001_0000_0000_0200'u64) != 10: return false
  true

const CtfeBitopsOk = ctfeBitopsCheck()
when not CtfeBitopsOk:
  {.error: "CTFE bitops check failed".}
assert CtfeBitopsOk
