{.feature: "staticContracts".}

import algorithm, hashes, assertions

# `Table` uses a Swiss-style hash table probing groups of eight slots.
# A control byte is empty (0), deleted (1), or occupied (high bit set,
# low seven bits from the hash). A probe stops at a group with an empty
# slot. Larger tables keep at least one slot empty per group on average,
# counting tombstones as used. Dead slots stay in the `=wasMoved` state so
# keys and values need no `HasDefault` and destroying the group seq releases
# only live entries.
const
  GroupSize = 8
  HighBits = 0x8080808080808080'u64
  LowBits = 0x7f7f7f7f7f7f7f7f'u64
  Ones = 0x0101010101010101'u64
  defaultInitialSize* = 32

type
  Keyable* = concept of Hashable ## Types usable as table keys: `Hashable` plus `==`.
    func `==`(a, b: Self): bool

  TableGroup[K, V] = object
    ctrl: uint64
    keys: array[GroupSize, K]
    vals: array[GroupSize, V]

  Table*[K, V] = object ## Generic hash map storing key/value pairs in a Swiss-style hash table.
    groups: seq[TableGroup[K, V]]
    count: int
    used: int # Live entries plus deleted slots.

func initGroup[K, V](g: var TableGroup[K, V]) {.inline.} =
  # Zero first so dead slots hold deterministic bytes (e.g. for `const Table`),
  # then run `=wasMoved` so types with non-zero moved-from sentinels stay valid.
  zeroMemIns(g)
  for j in 0 ..< GroupSize:
    `=wasMoved`(g.keys[j])
    `=wasMoved`(g.vals[j])

func newGroups[K, V](size: int): seq[TableGroup[K, V]] {.requires: size >= 0.} =
  result = newSeqUninit[TableGroup[K, V]](size)
  for i in 0 ..< result.len:
    initGroup(result[i])

func takeVal[T](x: var T): T {.nodestroy, inline.} =
  # Move `x` out without `HasDefault`, leaving it zeroed and in `=wasMoved` state.
  result = x
  zeroMemIns(x)
  `=wasMoved`(x)

func clearSlot[T](x: var T) {.inline.} =
  # Release a live slot without `HasDefault`, leaving it zeroed and in `=wasMoved` state.
  `=destroy`(x)
  zeroMemIns(x)
  `=wasMoved`(x)

func mixedHash(h: Hash): Hash {.inline.} =
  # Integer hashes are the identity. Mix high bits into both the group
  # and the fingerprint, even for IDs that differ only in the top byte.
  var x = h
  when sizeof(Hash) == 8:
    # SplitMix64 finalizer.
    x = (x xor (x shr 30)) * 0xbf58476d1ce4e5b9'u
    x = (x xor (x shr 27)) * 0x94d049bb133111eb'u
    result = x xor (x shr 31)
  else:
    # Same 32-bit mixer as `probeStart`.
    x = (x xor (x shr 16)) * 0x45d9f3b'u
    x = (x xor (x shr 16)) * 0x45d9f3b'u
    result = x xor (x shr 16)

func fingerprint(h: Hash): uint64 {.inline.} =
  uint64(h and 127'u) or 128'u64

func zeroBytes(x: uint64): uint64 {.inline.} =
  # Set the high bit of each zero byte. Clearing the high bits before the
  # addition prevents carries between neighbouring bytes.
  not (((x and LowBits) + LowBits) or x or LowBits)

func firstSlot(mask: uint64): int {.inline, ensures: 0 <= result and result < GroupSize.} =
  # Move the first matching bit to the low end of its byte. Multiplying
  # shifts the corresponding index into the top byte.
  # This is trailingZeroBits(mask) div 8 without a per-bit loop.
  let bit = (mask and (0'u64 - mask)) shr 7
  result = int(((bit * 0x0001020304050607'u64) shr 56) and 7'u64)

func copyGroup[K, V](dest: var TableGroup[K, V]; src: TableGroup[K, V]) {.inline.} =
  let ctrl = src.ctrl
  if ctrl != 0:
    dest.ctrl = ctrl
    var occupied = ctrl and HighBits
    while occupied != 0:
      let j = firstSlot(occupied)
      dest.keys[j] = src.keys[j]
      dest.vals[j] = src.vals[j]
      occupied = occupied and (occupied - 1)

func `=wasMoved`[K, V](t: var Table[K, V]) {.inline.} =
  `=wasMoved`(t.groups)
  t.count = 0
  t.used = 0

func `=dup`[K, V](src: Table[K, V]): Table[K, V] =
  # A refused allocation leaves a seq empty. Copy only occupied slots so
  # dead slots in `=wasMoved` state (uninitialized for trivial types) are never read.
  result = Table[K, V]()
  if src.count > 0:
    result.groups = newGroups[K, V](src.groups.len)
    if result.groups.len == src.groups.len:
      for i in 0 ..< src.groups.len:
        copyGroup(result.groups[i], src.groups[i])
      result.count = src.count
      result.used = src.used

func `=copy`[K, V](dest: var Table[K, V]; src: Table[K, V]) =
  if dest.groups.rawData != nil and dest.groups.rawData == src.groups.rawData:
    return
  var tmp = `=dup`(src)
  if tmp.count == src.count:
    dest = ensureMove tmp

func setControl(ctrl: var uint64; j: int; tag: uint64) {.inline.} =
  let shift = j * 8
  ctrl = (ctrl and not (255'u64 shl shift)) or (tag shl shift)

func setEntry[K, V](g: var TableGroup[K, V]; j: int; tag: uint64;
                    key: sink K; val: sink V) {.
    inline, requires: 0 <= j and j < GroupSize.} =
  setControl(g.ctrl, j, tag)
  g.keys[j] = key
  g.vals[j] = val

func removeEntry[K, V](g: var TableGroup[K, V]; j: int; tag: uint64) {.
    inline, requires: 0 <= j and j < GroupSize.} =
  setControl(g.ctrl, j, tag)
  clearSlot(g.keys[j])
  clearSlot(g.vals[j])

func popEntry[K, V](g: var TableGroup[K, V]; j: int; tag: uint64; val: var V) {.
    inline, requires: 0 <= j and j < GroupSize.} =
  setControl(g.ctrl, j, tag)
  clearSlot(g.keys[j])
  val = takeVal(g.vals[j])

func clearGroup[K, V](g: var TableGroup[K, V]) {.inline.} =
  let ctrl = g.ctrl
  if ctrl != 0:
    var occupied = ctrl and HighBits
    while occupied != 0:
      let j = firstSlot(occupied)
      clearSlot(g.keys[j])
      clearSlot(g.vals[j])
      occupied = occupied and (occupied - 1)
    g.ctrl = 0

iterator probes(h: Hash; n: int): int =
  # Triangular offsets visit every group once for a power-of-two size.
  var i = int((h shr 7) and uint(n - 1))
  for step in 0 ..< n:
    yield i
    i = (i + step + 1) and (n - 1)

func match[K: Keyable, V](g: TableGroup[K, V]; k: K; pattern: uint64): int {.inline.} =
  var candidates = zeroBytes(g.ctrl xor pattern)
  while candidates != 0:
    let j = firstSlot(candidates)
    if g.keys[j] == k: return j
    candidates = candidates and (candidates - 1)
  result = -1

func lookup[K: Keyable, V](t: Table[K, V]; k: K; h: Hash): int {.inline.} =
  # Non-negative result is the matching slot `group * GroupSize + slot`.
  # Negative result encodes the first vacant group on the probe path as `-1 - group`.
  let pattern = fingerprint(h) * Ones
  if t.groups.len == 1: return match(t.groups[0], k, pattern)
  var firstVacant = -1
  for i in probes(h, t.groups.len):
    {.assume: 0 <= i and i < t.groups.len.}
    let j = match(t.groups[i], k, pattern)
    if j >= 0: return i * GroupSize + j
    let ctrl = t.groups[i].ctrl
    if zeroBytes(ctrl) != 0:
      return -1 - (if firstVacant >= 0: firstVacant else: i)
    if firstVacant < 0 and (ctrl and HighBits) != HighBits:
      firstVacant = i
  if firstVacant >= 0:
    return -1 - firstVacant
  # The load limit guarantees a free slot even if all keys collide.
  raiseAssert "Table has no free slot"

func findSlot[K: Keyable, V](t: Table[K, V]; k: K): int {.inline.} =
  if t.count == 0: -1
  else: lookup(t, k, mixedHash(hash(k)))

func vacantGroup[K, V](groups: seq[TableGroup[K, V]]; h: Hash): int {.
    inline, ensures: 0 <= result and result < groups.len.} =
  for i in probes(h, groups.len):
    {.assume: 0 <= i and i < groups.len.}
    if (groups[i].ctrl and HighBits) != HighBits: return i
  # The load limit guarantees a free slot even if all keys collide.
  raiseAssert "Table has no free slot"

func place[K, V](t: var Table[K, V]; i: int; h: Hash; key: sink K; val: sink V): int {.
    inline, requires: 0 <= i and i < t.groups.len.} =
  let ctrl = t.groups[i].ctrl
  # Deletion never mixes empty slots and tombstones in one group.
  if zeroBytes(ctrl) != 0: inc t.used
  let j = firstSlot(not ctrl and HighBits)
  setEntry(t.groups[i], j, fingerprint(h), key, val)
  inc t.count
  result = i * GroupSize + j

func clear*[K, V](t: var Table[K, V]) =
  ## Remove all entries from `t` and keep the allocated groups for reuse.
  if t.used == 0: return
  for i in 0 ..< t.groups.len:
    clearGroup(t.groups[i])
  t.count = 0
  t.used = 0

func rebuild[K: Keyable, V](t: var Table[K, V]; size: int): bool {.requires: size >= 0.} =
  var fresh = Table[K, V](groups: newGroups[K, V](size))
  if fresh.groups.len == 0: return false
  for i in 0 ..< t.groups.len:
    var occupied = t.groups[i].ctrl and HighBits
    while occupied != 0:
      let j = firstSlot(occupied)
      let h = mixedHash(hash(t.groups[i].keys[j]))
      let dest = vacantGroup(fresh.groups, h)
      let k = takeVal(t.groups[i].keys[j])
      {.assume: 0 <= i and i < t.groups.len.}
      let v = takeVal(t.groups[i].vals[j])
      discard place(fresh, dest, h, k, v)
      occupied = occupied and (occupied - 1)
  t = ensureMove fresh
  result = true

func insertNew[K: Keyable, V](t: var Table[K, V]; key: sink K; val: sink V;
                              h: Hash; group: int): int {.inline.} =
  if t.groups.len == 0:
    t.groups = newGroups[K, V](1)
    if t.groups.len == 0: return -1
  var i = group
  if t.groups.len == 1:
    # A single group has no probe chain to terminate or tombstones to skip.
    if t.count < GroupSize:
      return place(t, 0, h, key, val)
    if not rebuild(t, 2): return -1
    i = -1
  elif t.count == 0 and t.used > 0:
    # Reclaim tombstone-only storage in place without allocating a second buffer.
    clear(t)
    i = -1
  let n = t.groups.len
  if i < 0:
    i = vacantGroup(t.groups, h)
  else:
    {.assume: 0 <= i and i < t.groups.len.}
  if t.used >= n * (GroupSize - 1) and zeroBytes(t.groups[i].ctrl) != 0:
    # Reusing a deleted slot consumes no extra space. When at least one
    # slot per group can be recovered, discard the tombstones without growing.
    let size = if t.count <= n * (GroupSize - 2): n else: n * 2
    if not rebuild(t, size): return -1
    i = vacantGroup(t.groups, h)
  result = place(t, i, h, key, val)

func groupsFor(initialSize: int): int {.ensures: result >= 0.} =
  if initialSize <= 0:
    return 0
  if initialSize <= GroupSize:
    return 1
  result = 2
  while result <= (high(int) div (GroupSize - 1)) div 2 and
      result * (GroupSize - 1) < initialSize:
    result = result shl 1
  # Bounded above by `(high(int) div (GroupSize - 1))`, so shifting cannot wrap.
  {.assume: result >= 0.}

func initTable*[K, V](initialSize = 0): Table[K, V] =
  ## Creates an empty table, optionally preallocating groups for `initialSize`
  ## entries. When `initialSize <= 0` (the default), the first insertion
  ## allocates one group.
  let n = groupsFor(initialSize)
  if n == 0:
    Table[K, V]()
  else:
    Table[K, V](groups: newGroups[K, V](n))

func contains*[K: Keyable, V](t: Table[K, V]; k: K): bool {.inline.} =
  ## True if `k` is stored in `t`.
  findSlot(t, k) >= 0

func hasKey*[K: Keyable, V](t: Table[K, V]; k: K): bool {.inline.} =
  ## Alias for `contains`.
  contains(t, k)

func hasKeyOrPut*[K: Keyable, V](t: var Table[K, V]; key: K; val: V): bool =
  ## True when `key` is present; otherwise inserts it with `val` and returns
  ## false.
  let h = mixedHash(hash(key))
  var group = -1
  if t.count > 0:
    let pos = lookup(t, key, h)
    if pos >= 0: return true
    group = -1 - pos
  discard insertNew(t, key, val, h, group)
  result = false

func getOrDefault*[K: Keyable, V: HasDefault](t: Table[K, V]; k: K): V =
  let pos = findSlot(t, k)
  if pos >= 0:
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    t.groups[i].vals[j]
  else:
    default(V)

func getOrDefault*[K: Keyable, V](t: Table[K, V]; k: K; fallback: V): V =
  ## Return `t[k]` if the key is present, otherwise `fallback`.
  let pos = findSlot(t, k)
  if pos >= 0:
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    t.groups[i].vals[j]
  else:
    fallback

func getOrQuit*[K: Keyable, V](t: Table[K, V]; k: K): var V =
  ## Like `[]`, but terminates the program if `k` is missing (after `assert`).
  let pos = findSlot(t, k)
  if pos < 0:
    raiseAssert "key not found"
  let i = pos div GroupSize
  let j = pos and (GroupSize - 1)
  {.assume: 0 <= i and i < t.groups.len.}
  t.groups[i].vals[j]

when defined(nimony):
  func `[]`*[K: Keyable, V](t: Table[K, V]; k: K): var V {.raises.} =
    ## Retrieves `k`'s value or raises `KeyError` when absent.
    let pos = findSlot(t, k)
    if pos < 0:
      raise KeyError
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    t.groups[i].vals[j]

else:
  func `[]`*[K, V](t: var Table[K, V]; k: K): var V {.raises.} =
    let pos = findSlot(t, k)
    if pos < 0:
      raise KeyError
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    t.groups[i].vals[j]

  func `[]`*[K, V](t: Table[K, V]; k: K): V {.raises.} =
    let pos = findSlot(t, k)
    if pos < 0:
      raise KeyError
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    t.groups[i].vals[j]

func `[]=`*[K: Keyable, V](t: var Table[K, V]; k: sink K; v: sink V) =
  ## Inserts or updates `k` with `v`.
  let h = mixedHash(hash(k))
  var group = -1
  if t.count > 0:
    let pos = lookup(t, k, h)
    if pos >= 0:
      let i = pos div GroupSize
      let j = pos and (GroupSize - 1)
      {.assume: 0 <= i and i < t.groups.len.}
      t.groups[i].vals[j] = v
      return
    group = -1 - pos
  discard insertNew(t, k, v, h, group)

func mgetOrPut*[K: Keyable, V](t: var Table[K, V]; k: sink K; v: sink V): var V =
  ## Returns `t[k]`, inserting `v` when `k` was missing; result is mutable.
  let h = mixedHash(hash(k))
  var pos = -1
  var group = -1
  if t.count > 0:
    pos = lookup(t, k, h)
    if pos < 0:
      group = -1 - pos
  if pos < 0:
    pos = insertNew(t, k, v, h, group)
    if pos < 0:
      raiseAssert "out of memory"
  let i = pos div GroupSize
  let j = pos and (GroupSize - 1)
  {.assume: 0 <= i and i < t.groups.len.}
  result = t.groups[i].vals[j]

func mgetOrPut*[K: Keyable, V: HasDefault](t: var Table[K, V];
    k: sink K): var V =
  mgetOrPut(t, k, default(V))

func len*[K, V](t: Table[K, V]): int {.inline.} =
  ## Number of key/value pairs stored in `t`.
  t.count

iterator pairs*[K, V](t: Table[K, V]): (lent K, lent V) =
  ## Yields every `(key, value)` stored in `t`.
  if t.count > 0:
    for i in 0 ..< t.groups.len:
      var occupied = t.groups[i].ctrl and HighBits
      while occupied != 0:
        let j = firstSlot(occupied)
        yield (t.groups[i].keys[j], t.groups[i].vals[j])
        occupied = occupied and (occupied - 1)

iterator mpairs*[K, V](t: Table[K, V]): (lent K, var V) =
  ## Mutable variant of `pairs` (values can be updated in place).
  if t.count > 0:
    for i in 0 ..< t.groups.len:
      var occupied = t.groups[i].ctrl and HighBits
      while occupied != 0:
        let j = firstSlot(occupied)
        yield (t.groups[i].keys[j], t.groups[i].vals[j])
        occupied = occupied and (occupied - 1)

iterator keys*[K, V](t: Table[K, V]): lent K =
  if t.count > 0:
    for i in 0 ..< t.groups.len:
      var occupied = t.groups[i].ctrl and HighBits
      while occupied != 0:
        yield t.groups[i].keys[firstSlot(occupied)]
        occupied = occupied and (occupied - 1)

iterator values*[K, V](t: Table[K, V]): lent V =
  if t.count > 0:
    for i in 0 ..< t.groups.len:
      var occupied = t.groups[i].ctrl and HighBits
      while occupied != 0:
        yield t.groups[i].vals[firstSlot(occupied)]
        occupied = occupied and (occupied - 1)

iterator mvalues*[K, V](t: var Table[K, V]): var V =
  if t.count > 0:
    for i in 0 ..< t.groups.len:
      var occupied = t.groups[i].ctrl and HighBits
      while occupied != 0:
        yield t.groups[i].vals[firstSlot(occupied)]
        occupied = occupied and (occupied - 1)

func del*[K: Keyable, V](t: var Table[K, V]; k: K) =
  ## Removes `k` from `t`; does nothing when it is absent.
  let pos = findSlot(t, k)
  if pos < 0: return
  let i = pos div GroupSize
  let j = pos and (GroupSize - 1)
  {.assume: 0 <= i and i < t.groups.len.}
  # A probe can only have passed this group if it had no empty slots.
  let tombstone = t.groups.len > 1 and zeroBytes(t.groups[i].ctrl) == 0
  if not tombstone: dec t.used
  removeEntry(t.groups[i], j, uint64(tombstone))
  dec t.count

func pop*[K: Keyable, V](t: var Table[K, V]; key: K; val: var V): bool =
  ## Removes `key` and stores its value in `val`.
  let pos = findSlot(t, key)
  if pos < 0: return false
  let i = pos div GroupSize
  let j = pos and (GroupSize - 1)
  {.assume: 0 <= i and i < t.groups.len.}
  let tombstone = t.groups.len > 1 and zeroBytes(t.groups[i].ctrl) == 0
  if not tombstone: dec t.used
  popEntry(t.groups[i], j, uint64(tombstone), val)
  dec t.count
  result = true

func take*[K: Keyable, V](t: var Table[K, V]; key: K; val: var V): bool {.inline.} =
  pop(t, key, val)

func toTable*[K: Keyable, V](pairs: openArray[(K, V)]): Table[K, V] =
  ## Creates a table containing `pairs`.
  result = initTable[K, V](pairs.len)
  for (key, val) in pairs:
    result[key] = val

func `$`*[K: Stringable, V: Stringable](t: Table[K, V]): string =
  if t.count == 0:
    return "{:}"
  result = "{"
  var first = true
  for k, v in pairs(t):
    if not first:
      result.add ", "
    first = false
    result.addQuoted k
    result.add ": "
    result.addQuoted v
  result.add "}"

func `==`*[K: Keyable, V: Equatable](s, t: Table[K, V]): bool =
  ## Content equality: insertion order and internal group layout do not matter.
  if s.count != t.count:
    return false
  for k, v in pairs(s):
    let pos = findSlot(t, k)
    if pos < 0:
      return false
    let i = pos div GroupSize
    let j = pos and (GroupSize - 1)
    {.assume: 0 <= i and i < t.groups.len.}
    if t.groups[i].vals[j] != v:
      return false
  true

# --------------------------- OrderedTable --------------------------------

const
  HashThreshold = 4
  growthFactor = 2

func mustRehash(length, counter: int): bool {.inline.} =
  result = (length < counter div 2 + counter) or (length - counter < 4)

type
  HashEntry = object
    fullhash: Hash
    position: int # index into `data`; 1 based so that 0 means "unfilled"

  OrderedTable*[K, V] = object ## Hash table that remembers insertion order.
    data: seq[(K, V)]
    hashes: seq[HashEntry]

func isIndexed(a: HashEntry): bool {.inline.} = a.position > 0

func probeStart(h: Hash): Hash {.inline.} =
  ## Where `h`'s linear probe sequence starts. The integer `hash`es are the
  ## identity, so dense keys (pool ids, positions) would otherwise occupy one
  ## run of adjacent slots, and every probe that lands in the run -- a miss, or
  ## a key displaced by an earlier one -- walks to its end. Scrambling the start
  ## spreads them; `fullhash` stays the plain hash.
  var x = h
  when sizeof(Hash) == 8:
    x = x xor (x shr 32)
  x = (x xor (x shr 16)) * 0x45d9f3b'u
  x = (x xor (x shr 16)) * 0x45d9f3b'u
  result = x xor (x shr 16)

func emptySlot(s: seq[HashEntry]; h: Hash): int {.requires: s.len > 0,
    ensures: 0 <= result and result < s.len, inline.} =
  ## The first unfilled slot on `h`'s linear probe sequence.
  var i = probeStart(h)
  while isIndexed(s[i and high(s).uint]): inc i
  result = int(i and high(s).uint)

func resize(t: var seq[HashEntry]) =
  # does not have to be generic.
  let newLen = if t.len == 0: 4 else: t.len * 2
  var s = newSeq[HashEntry](newLen)
  # the allocation failed: keep probing the old index, full as it is
  if s.len == 0: return
  for i in 0 ..< t.len:
    if isIndexed(t[i]):
      s[emptySlot(s, t[i].fullhash)] = t[i]
  t = ensureMove s

func otReadHash[K: Keyable, V](t: OrderedTable[K, V]; k: K): Hash {.inline.} =
  ## The hash a lookup needs. Tiny tables are scanned linearly.
  if t.hashes.len > 0: hash(k) else: 0

func otWriteHash[K: Keyable, V](t: OrderedTable[K, V]; k: K): Hash {.inline.} =
  ## The hash an insert needs. An insert can build the index, so this also
  ## hashes when `data` is about to cross `HashThreshold`.
  if t.hashes.len > 0 or t.data.len >= HashThreshold: hash(k) else: 0

func otRebuildHashPart[K: Keyable, V](t: var OrderedTable[K, V]) =
  ## Rebuilds the index after `data` was reordered. Drops the index when the
  ## dense part is small enough to scan.
  if t.data.len > HashThreshold:
    var size = HashThreshold * 2
    while size < t.data.len * 2:
      size = size * 2
    # doubled from a positive start and only until it outgrows `data`
    {.assume: size > 0.}
    t.hashes = newSeq[HashEntry](size)
    if t.hashes.len == 0: return
    for i in 0 ..< t.data.len:
      let fullhash = hash(t.data[i][0])
      t.hashes[emptySlot(t.hashes, fullhash)] = HashEntry(fullhash: fullhash, position: i+1)
  else:
    t.hashes.shrink(0)

func otFillHashPart[K: Keyable, V](t: var OrderedTable[K, V]) =
  ## Builds a COMPLETE index for `data`, or leaves `hashes` empty.
  ##
  ## Sized for what `data` already holds rather than a fixed minimum: this runs
  ## again after an earlier attempt could not allocate, by which time `data` may
  ## be far past `HashThreshold`, and an index too small for it would leave
  ## `emptySlot` with no free slot to find.
  var cap = HashThreshold*2
  while mustRehash(cap, t.data.len): cap = cap * 2
  # doubled from a positive start and only until it outgrows `data`
  {.assume: cap > 0.}
  t.hashes = newSeq[HashEntry](cap)
  if t.hashes.len == 0: return
  for i in 0 ..< t.data.len:
    let fullhash = hash(t.data[i][0])
    t.hashes[emptySlot(t.hashes, fullhash)] = HashEntry(fullhash: fullhash, position: i+1)

func otRawGet[K: Keyable, V](t: OrderedTable[K, V]; k: K; kh: Hash): int {.
    ensures: result < t.data.len.} =
  if t.data.len <= HashThreshold or t.hashes.len == 0:
    # No index: either the table is still tiny, or the index could not be
    # allocated. A linear scan is slow but correct, and correctness is what
    # matters here -- answering "absent" would make `[]=` store a second copy
    # of a key that is already present.
    for i in 0 ..< t.data.len:
      if t.data[i][0] == k: return i
  else:
    var h = probeStart(kh)
    while isIndexed(t.hashes[h and high(t.hashes).uint]):
      let d = t.hashes[h and high(t.hashes).uint]
      # `position` points into `data` for every filled entry; an entry that
      # does not is no match rather than a read past its end
      if d.fullhash == kh and d.position >= 1 and d.position <= t.data.len and
          t.data[d.position-1][0] == k:
        return d.position-1
      inc h
  result = -1

func otRawPut[K: Keyable, V](t: var OrderedTable[K, V]; k: sink K; v: sink V; h: Hash) =
  if t.hashes.len == 0:
    # `otFillHashPart` is the only thing that builds an index from `data`;
    # `resize` merely grows an existing one, so using it here would leave an
    # index that is non-empty and yet missing every key already stored, and
    # `otRawGet` would trust it.
    if t.data.len >= HashThreshold:
      otFillHashPart t
  elif mustRehash(t.hashes.len, t.data.len):
    resize t.hashes
    if mustRehash(t.hashes.len, t.data.len):
      # The index could not grow. Storing the pair anyway would eventually fill
      # every slot, and both probe loops in this module assume a free slot
      # exists -- a lookup for an absent key would then never terminate. Refuse
      # the insert instead: it is an allocation failure like any other, and the
      # table stays consistent and usable.
      return
  let oldLen = t.data.len
  t.data.add (k, v)
  # Two ways this can have no new entry to index: an index that could not be
  # allocated (`hashes` empty), or an `add` that could not allocate -- which
  # leaves `data` untouched, so `data.len` is the test. Indexing anyway would
  # write a slot whose `position` names an old pair: `otRawGet` compares keys
  # and so never matches it, but it stays filled forever, and enough of them
  # make `emptySlot` spin on a probe sequence with no free slot left.
  if t.data.len > oldLen and t.hashes.len > 0:
    t.hashes[emptySlot(t.hashes, h)] = HashEntry(fullhash: h, position: t.data.len)

func shiftDel[K: Keyable, V](t: var OrderedTable[K, V]; k: K) =
  ## Order-preserving `del`: shifts later entries down, then rebuilds the
  ## index because the shift renamed every entry's data position.
  let hc = otReadHash(t, k)
  let idx = otRawGet(t, k, hc)
  if idx < 0: return
  var j = idx
  while j < t.data.len - 1:
    let next = t.data[j+1]
    t.data[j] = next
    inc j
  if t.data.len > 0: t.data.shrink(t.data.len - 1)
  otRebuildHashPart(t)

func nextPowerOfTwo(x: int): int {.inline, ensures: result > 0.} =
  result = 1
  while result < x:
    result = result shl 1
  # `x` is a container size, so the power of two above it fits `int`
  {.assume: result > 0.}

func slotsNeeded(count: int): int {.inline, ensures: result > 0.} =
  ## Capacity for `count` entries, keeping at least four free slots. This is
  ## the same sizing rule as `mustRehash`.
  let wanted = if count < 0: 4 else: count div 2 + count + 4
  nextPowerOfTwo(wanted)

func initialProbe(hc: Hash; mask: int): int {.inline,
    requires: mask >= 0, ensures: 0 <= result and result <= mask.} =
  ## Home slot for `hc`; `mask` is one less than a power-of-two table size.
  result = int(hc and uint(mask))
  {.assume: 0 <= result and result <= mask.}

func nextProbe(h, mask: int): int {.inline, requires: mask >= 0,
    ensures: 0 <= result and result <= mask.} =
  result = (h + 1) and mask

func genHash[K: Hashable](key: K): Hash {.inline.} =
  result = hash(key)
  # A zero hash marks an empty slot, so real keys never carry one.
  if result == 0:
    result = 314159265'u

func initOrderedTable*[K, V](
    initialSize = defaultInitialSize): OrderedTable[K, V] =
  ## Creates a new empty ordered table.
  OrderedTable[K, V](data: newSeqOfCap[(K, V)](initialSize), hashes: @[])

func `[]=`*[K: Keyable, V](t: var OrderedTable[K, V]; key: sink K;
                          val: sink V) =
  let hc = otWriteHash(t, key)
  let idx = otRawGet(t, key, hc)
  if idx >= 0:
    t.data[idx][1] = val
  else:
    otRawPut(t, key, val, hc)

func toOrderedTable*[K: Keyable, V](
    pairs: openArray[(K, V)]): OrderedTable[K, V] =
  ## Creates an ordered table containing `pairs`. A repeated key keeps its
  ## first position and its last value.
  result = initOrderedTable[K, V](pairs.len)
  for (key, val) in pairs:
    result[key] = val

when defined(nimony):
  func `[]`*[K: Keyable, V](t: OrderedTable[K, V]; key: K): var V {.raises.} =
    ## Retrieves `key`'s value or raises `KeyError` when absent.
    let hc = otReadHash(t, key)
    let idx = otRawGet(t, key, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]
else:
  func `[]`*[K, V](t: var OrderedTable[K, V]; key: K): var V {.raises.} =
    let hc = otReadHash(t, key)
    let idx = otRawGet(t, key, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]

  func `[]`*[K, V](t: OrderedTable[K, V]; key: K): V {.raises.} =
    let hc = otReadHash(t, key)
    let idx = otRawGet(t, key, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]

func hasKey*[K: Keyable, V](t: OrderedTable[K, V]; key: K): bool =
  let hc = otReadHash(t, key)
  otRawGet(t, key, hc) >= 0

func contains*[K: Keyable, V](t: OrderedTable[K, V]; key: K): bool {.inline.} =
  hasKey(t, key)

func hasKeyOrPut*[K: Keyable, V](t: var OrderedTable[K, V]; key: K;
                                val: V): bool =
  let hc = otWriteHash(t, key)
  let index = otRawGet(t, key, hc)
  if index >= 0:
    result = true
  else:
    otRawPut(t, key, val, hc)
    result = false

func getOrDefault*[K: Keyable, V: HasDefault](
    t: OrderedTable[K, V]; key: K): V =
  let hc = otReadHash(t, key)
  let idx = otRawGet(t, key, hc)
  if idx >= 0:
    t.data[idx][1]
  else:
    default(V)

func getOrDefault*[K: Keyable, V](t: OrderedTable[K, V]; key: K;
                                  fallback: V): V =
  let hc = otReadHash(t, key)
  let idx = otRawGet(t, key, hc)
  if idx >= 0:
    t.data[idx][1]
  else:
    fallback

func getOrQuit*[K: Keyable, V](t: OrderedTable[K, V]; key: K): var V =
  let hc = otReadHash(t, key)
  let idx = otRawGet(t, key, hc)
  if idx < 0:
    raiseAssert "key not found"
  t.data[idx][1]

func mgetOrPut*[K: Keyable, V](t: var OrderedTable[K, V]; key: sink K;
                              val: sink V): var V =
  let hc = otWriteHash(t, key)
  var idx = otRawGet(t, key, hc)
  if idx < 0:
    let oldLen = t.data.len
    otRawPut(t, key, val, hc)
    idx = t.data.len-1
    # When the insert was refused, `data.len-1` names the pair before the one
    # asked for, so a reference to someone else's value would escape. Both tests
    # matter: `idx < 0` for a table that is still empty, and `len <= oldLen` for
    # a refusal that left a non-empty one. Keeping `idx < 0` explicit is also
    # what tells the contract prover that the index below is in range.
    if idx < 0 or t.data.len <= oldLen:
      raiseAssert "out of memory"
  result = t.data[idx][1]

func mgetOrPut*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V];
    key: sink K): var V =
  mgetOrPut(t, key, default(V))

func len*[K, V](t: OrderedTable[K, V]): int {.inline.} =
  t.data.len

func del*[K: Keyable, V](t: var OrderedTable[K, V]; key: K) =
  ## Removes `key`; does nothing when it is absent. Keeps the order.
  shiftDel(t, key)

func pop*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V]; key: K;
                         val: var V): bool =
  let hc = otReadHash(t, key)
  let idx = otRawGet(t, key, hc)
  if idx < 0:
    result = false
  else:
    val = move(t.data[idx][1])
    shiftDel(t, key)
    result = true

func take*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V]; key: K;
                          val: var V): bool {.inline.} =
  pop(t, key, val)

func clear*[K, V](t: var OrderedTable[K, V]) =
  t.data.shrink(0)
  t.hashes = @[]

proc sort*[K: Keyable, V](t: var OrderedTable[K, V];
    cmp: proc (x, y: (K, V)): int; order = SortOrder.Ascending) =
  ## Sorts the dense insertion-order sequence. Lookups still work afterwards.
  algorithm.sort(t.data, cmp, order)
  otRebuildHashPart(t)

iterator pairs*[K, V](t: OrderedTable[K, V]): (lent K, lent V) =
  for i in 0 ..< t.data.len:
    yield (t.data[i][0], t.data[i][1])

iterator mpairs*[K, V](t: var OrderedTable[K, V]): (lent K, var V) =
  for i in 0 ..< t.data.len:
    yield (t.data[i][0], t.data[i][1])

iterator keys*[K, V](t: OrderedTable[K, V]): lent K =
  for i in 0 ..< t.data.len:
    yield t.data[i][0]

iterator values*[K, V](t: OrderedTable[K, V]): lent V =
  for i in 0 ..< t.data.len:
    yield t.data[i][1]

iterator mvalues*[K, V](t: var OrderedTable[K, V]): var V =
  for i in 0 ..< t.data.len:
    yield t.data[i][1]

func `$`*[K: Stringable, V: Stringable](t: OrderedTable[K, V]): string =
  if t.data.len == 0:
    return "{:}"
  result = "{"
  var first = true
  for i in 0 ..< t.data.len:
    if not first:
      result.add ", "
    first = false
    result.addQuoted t.data[i][0]
    result.add ": "
    result.addQuoted t.data[i][1]
  result.add "}"

func `==`*[K: Keyable, V: Equatable](s, t: OrderedTable[K, V]): bool =
  ## Ordered equality: both the contents and the order must match.
  if s.data.len != t.data.len:
    return false
  for i in 0 ..< s.data.len:
    if s.data[i][0] != t.data[i][0] or
        s.data[i][1] != t.data[i][1]:
      return false
  true

# ----------------------------- CountTable --------------------------------

type
  CountEntry[K] = tuple[key: K, val: int]
  CountEntrySeq[K] = seq[CountEntry[K]]
  CountTable*[K] = object ## Hash table that counts the occurrences of keys.
    data: CountEntrySeq[K]
    counter: int
    isSorted: bool

func ctRawGet[K: Keyable](t: CountTable[K]; key: K): int =
  result = -1
  if t.data.len > 0:
    let mask = t.data.len - 1
    var h = initialProbe(genHash(key), mask)
    var searching = true
    while searching and 0 <= h and h < t.data.len and
        t.data[h].val != 0:
      if t.data[h].key == key:
        result = h
        searching = false
      else:
        h = nextProbe(h, mask)
    if searching:
      result = -1 - h

func ctRawInsert[K](data: var CountEntrySeq[K]; key: sink K; val: int;
                    h: int) {.requires: 0 <= h and h < data.len.} =
  data[h] = (key: key, val: val)

func ctInitImpl[K](t: var CountTable[K]; initialSize: int): bool =
  let correctSize = slotsNeeded(initialSize)
  var s = newSeq[CountEntry[K]](correctSize)
  if s.len < correctSize:
    return false
  t.data = s
  t.counter = 0
  t.isSorted = false
  true

func ctCheckIfInitialized[K](t: var CountTable[K]): bool =
  if t.data.len > 0:
    return true
  ctInitImpl(t, defaultInitialSize)

func ctEnlarge[K: Keyable and HasDefault](t: var CountTable[K]): bool =
  let oldLen = t.data.len
  if oldLen == 0:
    return false
  var n = newSeq[CountEntry[K]](oldLen * growthFactor)
  if n.len < oldLen * growthFactor:
    return false
  swap(t.data, n)
  let dataLen = t.data.len
  if dataLen == 0:
    return false
  let mask = dataLen - 1
  for i in 0 ..< n.len:
    if n[i].val != 0:
      var j = initialProbe(genHash(n[i].key), mask)
      while 0 <= j and j < t.data.len and
          t.data[j].val != 0:
        j = nextProbe(j, mask)
      let v = n[i].val
      {.assume: 0 <= j and j < t.data.len.}
      ctRawInsert(t.data, move(n[i].key), v, j)
  true

func putCount[K: Keyable and HasDefault](t: var CountTable[K]; key: K; val: int;
                          index: int): bool =
  ## Inserts a missing key with a positive count.
  var idx = index
  {.assume: t.data.len > t.counter.}
  if mustRehash(t.data.len, t.counter):
    if not ctEnlarge(t):
      return false
    idx = ctRawGet(t, key)
  idx = -1 - idx
  {.assume: 0 <= idx and idx < t.data.len.}
  ctRawInsert(t.data, key, val, idx)
  inc t.counter
  true

func clearEntry[K](e: var CountEntry[K]) {.inline.} =
  ## Empties a slot without needing `default(K)`: `val == 0` marks a slot as
  ## unused and its key is not read then, so the key only has to give up
  ## what it owns: `=destroy` then `=wasMoved`, not `move`, which would
  ## need `default(K)`.
  `=destroy`(e.key)
  `=wasMoved`(e.key)
  e.val = 0

func countDelIdx[K: Keyable and HasDefault](t: var CountTable[K]; i: int) =
  if i < 0 or i >= t.data.len:
    return
  let dataLen = t.data.len
  if dataLen == 0:
    return
  let mask = dataLen - 1
  var i = i
  dec t.counter
  block outer:
    while true:
      var j = i
      {.assume: 0 <= i and i < t.data.len.}
      clearEntry(t.data[i])
      while true:
        i = nextProbe(i, mask)
        {.assume: 0 <= i and i < t.data.len.}
        if t.data[i].val == 0:
          break outer
        let r = initialProbe(genHash(t.data[i].key), mask)
        if not ((i >= r and r > j) or (r > j and j > i) or (j > i and i >= r)):
          break
      {.assume: 0 <= j and j < t.data.len.}
      t.data[j] = move(t.data[i])

func initCountTable*[K](initialSize = defaultInitialSize): CountTable[K] =
  ## Creates a new empty count table.
  result = CountTable[K](
      data: default(CountEntrySeq[K]), counter: 0, isSorted: false)
  discard ctInitImpl(result, initialSize)

func toCountTable*[K: Keyable and HasDefault](keys: openArray[K]): CountTable[K] =
  ## Counts how often each element of `keys` occurs.
  result = initCountTable[K](keys.len)
  for key in keys:
    result.inc(key)

func `[]`*[K: Keyable](t: CountTable[K]; key: K): int =
  ## Returns the count of `key`, or zero when absent.
  assert(not t.isSorted, "CountTable must not be used after sorting")
  let index = ctRawGet(t, key)
  if index >= 0:
    {.assume: 0 <= index and index < t.data.len.}
    t.data[index].val
  else:
    0

func `[]=`*[K: Keyable and HasDefault](t: var CountTable[K]; key: K; val: int) =
  assert(not t.isSorted, "CountTable must not be used after sorting")
  assert(val >= 0, "CountTable values must be non-negative")
  if val == 0:
    t.del(key)
    return
  if not ctCheckIfInitialized(t):
    return
  let index = ctRawGet(t, key)
  if index >= 0:
    {.assume: 0 <= index and index < t.data.len.}
    t.data[index].val = val
  else:
    discard putCount(t, key, val, index)

func inc*[K: Keyable and HasDefault](t: var CountTable[K]; key: K; val = 1) =
  ## Increments `t[key]` by `val`.
  assert(not t.isSorted, "CountTable must not be used after sorting")
  if not ctCheckIfInitialized(t):
    return
  let index = ctRawGet(t, key)
  if index >= 0:
    {.assume: 0 <= index and index < t.data.len.}
    let next = t.data[index].val + val
    if next == 0:
      countDelIdx(t, index)
    else:
      t.data[index].val = next
  elif val != 0:
    discard putCount(t, key, val, index)

func len*[K](t: CountTable[K]): int {.inline.} =
  t.counter

func smallest*[K](t: CountTable[K]): CountEntry[K] =
  assert(t.len > 0, "counttable is empty")
  var minIdx = -1
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      if minIdx < 0:
        minIdx = h
      else:
        {.assume: 0 <= minIdx and minIdx < t.data.len.}
        if t.data[minIdx].val > t.data[h].val:
          minIdx = h
  assert minIdx >= 0
  {.assume: 0 <= minIdx and minIdx < t.data.len.}
  result = (t.data[minIdx].key, t.data[minIdx].val)

func largest*[K](t: CountTable[K]): CountEntry[K] =
  assert(t.len > 0, "counttable is empty")
  var maxIdx = -1
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      if maxIdx < 0:
        maxIdx = h
      else:
        {.assume: 0 <= maxIdx and maxIdx < t.data.len.}
        if t.data[maxIdx].val < t.data[h].val:
          maxIdx = h
  assert maxIdx >= 0
  {.assume: 0 <= maxIdx and maxIdx < t.data.len.}
  result = (t.data[maxIdx].key, t.data[maxIdx].val)

func hasKey*[K: Keyable](t: CountTable[K]; key: K): bool =
  assert(not t.isSorted, "CountTable must not be used after sorting")
  ctRawGet(t, key) >= 0

func contains*[K: Keyable](t: CountTable[K]; key: K): bool {.inline.} =
  hasKey(t, key)

func getOrDefault*[K: Keyable](t: CountTable[K]; key: K; def = 0): int =
  let index = ctRawGet(t, key)
  if index >= 0:
    {.assume: 0 <= index and index < t.data.len.}
    t.data[index].val
  else:
    def

func del*[K: Keyable and HasDefault](t: var CountTable[K]; key: K) =
  ## Removes `key`; does nothing when it is absent.
  if t.data.len == 0:
    return
  let mask = t.data.len - 1
  var h = initialProbe(genHash(key), mask)
  {.assume: 0 <= h and h < t.data.len.}
  while 0 <= h and h < t.data.len and t.data[h].val != 0:
    if t.data[h].key == key:
      countDelIdx(t, h)
      return
    h = nextProbe(h, mask)
    {.assume: 0 <= h and h < t.data.len.}

func pop*[K: Keyable and HasDefault](t: var CountTable[K]; key: K; val: var int): bool =
  let index = ctRawGet(t, key)
  if index < 0:
    return false
  {.assume: 0 <= index and index < t.data.len.}
  val = t.data[index].val
  countDelIdx(t, index)
  true

func clear*[K](t: var CountTable[K]) =
  for i in 0 ..< t.data.len:
    clearEntry(t.data[i])
  t.counter = 0
  t.isSorted = false

func ctCmp[K](a, b: CountEntry[K]): int =
  if a.val < b.val: -1
  elif a.val > b.val: 1
  else: 0

proc sort*[K](t: var CountTable[K]; order = SortOrder.Descending) =
  ## Sorts by count. Once sorted, the table must not be modified.
  algorithm.sort(t.data, proc (x, y: CountEntry[K]): int = ctCmp(x, y), order)
  t.isSorted = true

proc merge*[K: Keyable and HasDefault](s: var CountTable[K]; t: CountTable[K]) =
  assert(not s.isSorted, "CountTable must not be used after sorting")
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      s.inc(t.data[h].key, t.data[h].val)

iterator pairs*[K](t: CountTable[K]): (lent K, int) =
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      yield (t.data[h].key, t.data[h].val)

iterator mpairs*[K](t: var CountTable[K]): (lent K, var int) =
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      yield (t.data[h].key, t.data[h].val)

iterator keys*[K](t: CountTable[K]): lent K =
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      yield t.data[h].key

iterator values*[K](t: CountTable[K]): int =
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      yield t.data[h].val

iterator mvalues*[K](t: var CountTable[K]): var int =
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      yield t.data[h].val

func `$`*[K: Stringable](t: CountTable[K]): string =
  if t.counter == 0:
    return "{:}"
  result = "{"
  var first = true
  for h in 0 ..< t.data.len:
    if t.data[h].val != 0:
      if not first:
        result.add ", "
      first = false
      result.addQuoted t.data[h].key
      result.add ": "
      result.addQuoted t.data[h].val
  result.add "}"

func `==`*[K: Keyable](s, t: CountTable[K]): bool =
  if s.counter != t.counter:
    return false
  if s.counter == 0:
    return true
  if t.data.len == 0:
    return false
  let mask = t.data.len - 1
  for h in 0 ..< s.data.len:
    if s.data[h].val != 0:
      let hc = genHash(s.data[h].key)
      var i = initialProbe(hc, mask)
      var found = false
      while 0 <= i and i < t.data.len and t.data[i].val != 0:
        if t.data[i].key == s.data[h].key:
          if t.data[i].val != s.data[h].val:
            return false
          found = true
          break
        i = nextProbe(i, mask)
      if not found:
        return false
  true

when isMainModule:
  import std/syncio

  var tab: Table[string, int] = initTable[string, int]()
  for i in 0..<1000:
    tab[$i] = i
    assert hasKey(tab, $i)
    assert not hasKey(tab, $(i+1))
    assert tab[$i] == i
  #echo tab.data
  #echo tab.hashes
  assert tab.hasKey("100")
  echo tab.getOrDefault("500")
  echo tab["600"]
  tab.mgetOrPut("abc", -12) = -24
  echo tab["abc"]
