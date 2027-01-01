{.feature: "staticContracts".}

import algorithm, hashes, assertions

# Exercise the width transition without a multi-gigabyte allocation.
when defined(nimTestTinyTableIndex):
  type CompactWord = uint8
else:
  type CompactWord = uint32

type
  Keyable* = concept of Hashable ## Types usable as table keys: `Hashable` plus `==`.
    func `==`(a, b: Self): bool

  # One allocation for two independent roles. At index i, head belongs to
  # bucket i, while the other fields belong to data[i] in any bucket.
  # Positions are one-based so zero ends a chain, even for a zero hash.
  HashEntry[I] = object
    head, prev, next, hashCode: I

  HashIndex = object
    case wide: bool
    of false: small: seq[HashEntry[CompactWord]]
    of true: large: seq[HashEntry[uint]]

  Table*[K, V] = object ## Generic hash map storing key/value pairs (linear scan when tiny, bucket chains otherwise).
    data: seq[(K, V)]
    hashes: HashIndex

func fitsCompact(size: int): bool {.inline.} =
  # Every slot can become a row. Its one-based position must fit too.
  uint(size) <= uint(high(CompactWord))

func len(s: HashIndex): int {.inline.} =
  if s.wide: s.large.len else: s.small.len

func mustRehash(length, counter: int): bool {.inline.} =
  result = (length < counter div 2 + counter) or (length - counter < 4)

func nextPowerOfTwo(x: int): int {.inline, ensures: result > 0.} =
  result = 1
  while result < x:
    result = result shl 1
  # `x` is a container size, so the power of two above it fits `int`
  {.assume: result > 0.}

func initialProbe(hc: Hash; mask: int): int {.inline,
    requires: mask >= 0, ensures: 0 <= result and result <= mask.} =
  ## Home slot for `hc`; `mask` is one less than a power-of-two table size.
  result = int(hc and uint(mask))
  {.assume: 0 <= result and result <= mask.}

func mixHash(h: Hash): Hash {.inline.} =
  # Integer hashes are the identity. Spread high bits into the bucket mask.
  var x = h
  when sizeof(Hash) == 8:
    x = x xor (x shr 32)
  x = (x xor (x shr 16)) * 0x45d9f3b'u
  x = (x xor (x shr 16)) * 0x45d9f3b'u
  result = x xor (x shr 16)

func link[I](s: var seq[HashEntry[I]]; idx: int; h: Hash) {.
    requires: 0 <= idx and idx < s.len.} =
  let bucket = initialProbe(h, high(s))
  let first = s[bucket].head
  let head = s[idx].head
  # The bucket mask only uses bits retained by the cached hash.
  s[idx] = HashEntry[I](head: head, prev: I(0), hashCode: cast[I](h), next: first)
  let pos = int(first)
  if pos > 0 and pos <= s.len: s[pos-1].prev = I(idx+1)
  {.assume: 0 <= bucket and bucket < s.len.} # Only elements changed.
  s[bucket].head = I(idx+1)

func unlink[I](s: var seq[HashEntry[I]]; idx: int) {.
    requires: 0 <= idx and idx < s.len.} =
  let p = int(s[idx].prev)
  let n = int(s[idx].next)
  if p > 0 and p <= s.len:
    s[p-1].next = I(n)
  else:
    let bucket = initialProbe(Hash(s[idx].hashCode), high(s))
    s[bucket].head = I(n)
  if n > 0 and n <= s.len: s[n-1].prev = I(p)

func resize[I](s: var seq[HashEntry[I]]) =
  # Called only when all dense rows are occupied.
  var bigger = newSeq[HashEntry[I]](s.len * 2)
  if bigger.len <= s.len: return
  for i in 0 ..< s.len:
    {.assume: i < bigger.len.}
    link(bigger, i, Hash(s[i].hashCode))
  s = ensureMove bigger

const
  HashThreshold = 4
  defaultInitialSize* = 32
  growthFactor = 2

func readHash[K: Keyable, V](t: Table[K, V]; k: K): Hash {.inline.} =
  ## The hash a lookup needs. Tiny tables are scanned linearly.
  if t.hashes.len > 0: mixHash(hash(k)) else: 0

func writeHash[K: Keyable, V](t: Table[K, V]; k: K): Hash {.inline.} =
  ## The hash an insert needs. An insert can build the index, so this also
  ## hashes when `data` is about to cross `HashThreshold`.
  if t.hashes.len > 0 or t.data.len >= HashThreshold: mixHash(hash(k)) else: 0

func fillHashPart[K: Keyable, V, I](data: seq[(K, V)]; s: var seq[HashEntry[I]]) =
  if s.len == 0: return
  for i in 0 ..< data.len:
    {.assume: i < s.len.} # A successful allocation covers all rows.
    link(s, i, mixHash(hash(data[i][0])))

func buildIndex[K: Keyable, V](data: seq[(K, V)]): HashIndex =
  # Cover every row plus the next insert, even after an allocation failure.
  let size = nextPowerOfTwo(data.len + 1)
  if fitsCompact(size):
    result = HashIndex(wide: false, small: newSeq[HashEntry[CompactWord]](size))
    fillHashPart(data, result.small)
  else:
    result = HashIndex(wide: true, large: newSeq[HashEntry[uint]](size))
    fillHashPart(data, result.large)

func rebuildHashPart[K: Keyable, V](t: var Table[K, V]) =
  if t.data.len > HashThreshold: t.hashes = buildIndex(t.data)
  else: t.hashes = default(HashIndex)

func findInChain[K: Keyable, V; I: Equatable](data: seq[(K, V)];
    s: seq[HashEntry[I]]; k: K; kh: Hash): int {.inline, ensures: result < data.len.} =
  if s.len > 0:
    let code = cast[I](kh)
    var pos = int(s[initialProbe(kh, high(s))].head)
    while pos > 0 and pos <= data.len and pos <= s.len:
      let i = pos - 1
      if s[i].hashCode == code and data[i][0] == k: return i
      pos = int(s[i].next)
  result = -1

func rawGet[K: Keyable, V](t: Table[K, V]; k: K; kh: Hash): int {.
    ensures: result < t.data.len.} =
  if t.data.len <= HashThreshold or t.hashes.len == 0:
    # No index: either the table is still tiny, or the index could not be
    # allocated. A linear scan is slow but correct, and correctness is what
    # matters here -- answering "absent" would make `[]=` store a second copy
    # of a key that is already present.
    for i in 0 ..< t.data.len:
      if t.data[i][0] == k: return i
    result = -1
  elif t.hashes.wide:
    result = findInChain(t.data, t.hashes.large, k, kh)
  else:
    result = findInChain(t.data, t.hashes.small, k, kh)

func contains*[K: Keyable, V](t: Table[K, V]; k: K): bool {.inline.} =
  ## True if `k` is stored in `t`.
  let hc = readHash(t, k)
  rawGet(t, k, hc) >= 0

func hasKey*[K: Keyable, V](t: Table[K, V]; k: K): bool {.inline.} =
  ## Alias for `contains`.
  contains(t, k)

func hasKeyOrPut*[K: Keyable, V](t: var Table[K, V]; key: K; val: V): bool =
  ## True when `key` is present; otherwise inserts it with `val` and returns
  ## false.
  let hc = writeHash(t, key)
  let index = rawGet(t, key, hc)
  if index >= 0:
    result = true
  else:
    rawPut(t, key, val, hc)
    result = false

func getOrDefault*[K: Keyable, V: HasDefault](t: Table[K, V]; k: K): V =
  let hc = readHash(t, k)
  let idx = rawGet(t, k, hc)
  if idx >= 0:
    t.data[idx][1]
  else:
    default(V)

func getOrDefault*[K: Keyable, V](t: Table[K, V]; k: K; fallback: V): V =
  ## Return `t[k]` if the key is present, otherwise `fallback`.
  let hc = readHash(t, k)
  let idx = rawGet(t, k, hc)
  if idx >= 0:
    t.data[idx][1]
  else:
    fallback

func getOrQuit*[K: Keyable, V](t: Table[K, V]; k: K): var V =
  ## Like `[]`, but terminates the program if `k` is missing (after `assert`).
  let hc = readHash(t, k)
  let idx = rawGet(t, k, hc)
  if idx < 0:
    raiseAssert "key not found"
  t.data[idx][1]

when defined(nimony):
  func `[]`*[K: Keyable, V](t: Table[K, V]; k: K): var V {.raises.} =
    ## Retrieves `k`'s value or raises `KeyError` when absent.
    let hc = readHash(t, k)
    let idx = rawGet(t, k, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]

else:
  func `[]`*[K, V](t: var Table[K, V]; k: K): var V {.raises.} =
    let hc = readHash(t, k)
    let idx = rawGet(t, k, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]

  func `[]`*[K, V](t: Table[K, V]; k: K): V {.raises.} =
    let hc = readHash(t, k)
    let idx = rawGet(t, k, hc)
    if idx < 0:
      raise KeyError
    t.data[idx][1]

func growIndex[K: Keyable, V](t: var Table[K, V]) =
  if t.hashes.wide:
    resize t.hashes.large
  elif fitsCompact(t.hashes.small.len * 2):
    resize t.hashes.small
  else:
    # Wider masks may need bits discarded by the compact cache. Rehash
    # once, keeping the old index intact if the allocation fails.
    var bigger = buildIndex(t.data)
    if bigger.len > 0: t.hashes = ensureMove bigger

func rawPut[K: Keyable, V](t: var Table[K, V]; k: sink K; v: sink V; h: Hash) =
  let size = t.hashes.len
  if size == 0:
    if t.data.len >= HashThreshold: t.hashes = buildIndex(t.data)
  elif size == t.data.len:
    growIndex(t)
    # A full index must grow before we can give another pair a link.
    if t.hashes.len == t.data.len: return
  let oldLen = t.data.len
  t.data.add (k, v)
  # Either allocation may be refused. Only link a row that was appended.
  if t.data.len > oldLen:
    if t.hashes.wide:
      if oldLen < t.hashes.large.len: link(t.hashes.large, oldLen, h)
    elif oldLen < t.hashes.small.len:
      link(t.hashes.small, oldLen, h)

func `[]=`*[K: Keyable, V](t: var Table[K, V]; k: sink K; v: sink V) =
  ## Inserts or updates `k` with `v`.
  let hc = writeHash(t, k)
  let idx = rawGet(t, k, hc)
  if idx >= 0:
    t.data[idx][1] = v
  else:
    rawPut(t, k, v, hc)

func mgetOrPut*[K: Keyable, V](t: var Table[K, V]; k: sink K; v: sink V): var V =
  ## Returns `t[k]`, inserting `v` when `k` was missing; result is mutable.
  let hc = writeHash(t, k)
  var idx = rawGet(t, k, hc)
  if idx < 0:
    let oldLen = t.data.len
    rawPut(t, k, v, hc)
    idx = t.data.len-1
    # When the insert was refused, `data.len-1` names the pair before the one
    # asked for, so a reference to someone else's value would escape. Both tests
    # matter: `idx < 0` for a table that is still empty, and `len <= oldLen` for
    # a refusal that left a non-empty one. Keeping `idx < 0` explicit is also
    # what tells the contract prover that the index below is in range.
    if idx < 0 or t.data.len <= oldLen:
      raiseAssert "out of memory"
  result = t.data[idx][1]

func mgetOrPut*[K: Keyable, V: HasDefault](t: var Table[K, V];
    k: sink K): var V =
  mgetOrPut(t, k, default(V))

func len*[K, V](t: Table[K, V]): int {.inline.} =
  ## Number of key/value pairs stored in `t`.
  t.data.len

iterator pairs*[K, V](t: Table[K, V]): (lent K, lent V) =
  ## Yields every `(key, value)` stored in `t`.
  for i in 0 ..< t.data.len:
    yield (t.data[i][0], t.data[i][1])

iterator mpairs*[K, V](t: Table[K, V]): (lent K, var V) =
  ## Mutable variant of `pairs` (values can be updated in place).
  for i in 0 ..< t.data.len:
    yield (t.data[i][0], t.data[i][1])

iterator keys*[K, V](t: Table[K, V]): lent K =
  for i in 0 ..< t.data.len:
    yield t.data[i][0]

iterator values*[K, V](t: Table[K, V]): lent V =
  for i in 0 ..< t.data.len:
    yield t.data[i][1]

iterator mvalues*[K, V](t: var Table[K, V]): var V =
  for i in 0 ..< t.data.len:
    yield t.data[i][1]

func removeLink[I](s: var seq[HashEntry[I]]; idx, last: int) {.
    requires: 0 <= idx and idx <= last.} =
  if last < s.len:
    # Unlink in sequence since the two rows can be neighbours.
    unlink(s, idx)
    if idx != last:
      {.assume: 0 <= last and last < s.len.}
      let h = Hash(s[last].hashCode)
      unlink(s, last)
      {.assume: idx < s.len.}
      link(s, idx, h)

func removeAt[K: Keyable, V](t: var Table[K, V]; idx: int) {.
    requires: 0 <= idx and idx < t.data.len.} =
  let last = t.data.len - 1
  if t.hashes.wide: removeLink(t.hashes.large, idx, last)
  else: removeLink(t.hashes.small, idx, last)
  {.assume: 0 <= idx and idx <= last and last == t.data.len - 1.}
  if idx != last: swap t.data[idx], t.data[last]
  t.data.shrink(last)

func del*[K: Keyable, V](t: var Table[K, V]; k: K) =
  ## Removes `k` if present. After lookup, index repair takes constant time.
  ## The last pair fills the gap. `OrderedTable.del` keeps the order.
  let idx = rawGet(t, k, readHash(t, k))
  if idx >= 0: removeAt(t, idx)

func pop*[K: Keyable, V: HasDefault](t: var Table[K, V]; key: K; val: var V): bool =
  ## Removes `key` and stores its value in `val`.
  let idx = rawGet(t, key, readHash(t, key))
  result = idx >= 0
  if idx >= 0:
    val = move(t.data[idx][1])
    {.assume: idx < t.data.len.} # Moving the value leaves the row in place.
    removeAt(t, idx)

func take*[K: Keyable, V: HasDefault](t: var Table[K, V]; key: K; val: var V): bool {.inline.} =
  pop(t, key, val)

func shiftDel[K: Keyable, V](t: var Table[K, V]; k: K) =
  ## Order-preserving `del`: shifts later entries down, then rebuilds the
  ## index because the shift renamed every entry's data position.
  let hc = readHash(t, k)
  let idx = rawGet(t, k, hc)
  if idx < 0: return
  var j = idx
  while j < t.data.len - 1:
    let next = t.data[j+1]
    t.data[j] = next
    inc j
  if t.data.len > 0: t.data.shrink(t.data.len - 1)
  rebuildHashPart(t)

func initTable*[K, V](initialSize = defaultInitialSize): Table[K, V] =
  ## Creates an empty table, reserving room for `initialSize` entries.
  ##
  ## The dense pair sequence can reserve capacity without exposing empty
  ## entries; the hash index is built lazily once the table outgrows the
  ## linear-scan threshold.
  Table[K, V](data: newSeqOfCap[(K, V)](initialSize))

func toTable*[K: Keyable, V](pairs: openArray[(K, V)]): Table[K, V] =
  ## Creates a table containing `pairs`.
  result = initTable[K, V](pairs.len)
  for (key, val) in pairs:
    result[key] = val

func clear*[K, V](t: var Table[K, V]) =
  ## Remove all entries from `t`.
  t.data.shrink(0)
  t.hashes = default(HashIndex)

func `$`*[K: Stringable, V: Stringable](t: Table[K, V]): string =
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

func `==`*[K: Keyable, V: Equatable](s, t: Table[K, V]): bool =
  ## Content equality: insertion order and internal index layout do not matter.
  if s.data.len != t.data.len:
    return false
  for i in 0 ..< s.data.len:
    let hc = readHash(t, s.data[i][0])
    let idx = rawGet(t, s.data[i][0], hc)
    if idx < 0 or t.data[idx][1] != s.data[i][1]:
      return false
  true

# --------------------------- OrderedTable --------------------------------

func slotsNeeded(count: int): int {.inline, ensures: result > 0.} =
  ## Capacity for `count` entries, keeping at least four free slots. This is
  ## the same sizing rule as `mustRehash`.
  let wanted = if count < 0: 4 else: count div 2 + count + 4
  nextPowerOfTwo(wanted)

func nextProbe(h, mask: int): int {.inline, requires: mask >= 0,
    ensures: 0 <= result and result <= mask.} =
  result = (h + 1) and mask

func genHash[K: Hashable](key: K): Hash {.inline.} =
  result = hash(key)
  # A zero hash marks an empty slot, so real keys never carry one.
  if result == 0:
    result = 314159265'u

type
  OrderedTable*[K, V] = object ## Hash table that remembers insertion order.
    inner: Table[K, V]

func initOrderedTable*[K, V](
    initialSize = defaultInitialSize): OrderedTable[K, V] =
  ## Creates a new empty ordered table.
  result = OrderedTable[K, V](inner: initTable[K, V](initialSize))

func toOrderedTable*[K: Keyable, V](
    pairs: openArray[(K, V)]): OrderedTable[K, V] =
  ## Creates an ordered table containing `pairs`. A repeated key keeps its
  ## first position and its last value.
  result = OrderedTable[K, V](inner: toTable(pairs))

func `[]=`*[K: Keyable, V](t: var OrderedTable[K, V]; key: sink K;
                          val: sink V) =
  t.inner[key] = val

when defined(nimony):
  func `[]`*[K: Keyable, V](t: OrderedTable[K, V]; key: K): var V {.raises.} =
    ## Retrieves `key`'s value or raises `KeyError` when absent.
    t.inner[key]
else:
  func `[]`*[K, V](t: var OrderedTable[K, V]; key: K): var V {.raises.} =
    t.inner[key]

  func `[]`*[K, V](t: OrderedTable[K, V]; key: K): V {.raises.} =
    t.inner[key]

func hasKey*[K: Keyable, V](t: OrderedTable[K, V]; key: K): bool =
  t.inner.hasKey(key)

func contains*[K: Keyable, V](t: OrderedTable[K, V]; key: K): bool {.inline.} =
  t.inner.contains(key)

func hasKeyOrPut*[K: Keyable, V](t: var OrderedTable[K, V]; key: K;
                                val: V): bool =
  t.inner.hasKeyOrPut(key, val)

func getOrDefault*[K: Keyable, V: HasDefault](
    t: OrderedTable[K, V]; key: K): V =
  t.inner.getOrDefault(key)

func getOrDefault*[K: Keyable, V](t: OrderedTable[K, V]; key: K;
                                  fallback: V): V =
  t.inner.getOrDefault(key, fallback)

func getOrQuit*[K: Keyable, V](t: OrderedTable[K, V]; key: K): var V =
  t.inner.getOrQuit(key)

func mgetOrPut*[K: Keyable, V](t: var OrderedTable[K, V]; key: sink K;
                              val: sink V): var V =
  t.inner.mgetOrPut(key, val)

func mgetOrPut*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V];
    key: sink K): var V =
  mgetOrPut(t, key, default(V))

func len*[K, V](t: OrderedTable[K, V]): int {.inline.} =
  t.inner.len

func del*[K: Keyable, V](t: var OrderedTable[K, V]; key: K) =
  ## Removes `key`; does nothing when it is absent. Keeps the order.
  shiftDel(t.inner, key)

func pop*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V]; key: K;
                         val: var V): bool =
  result = t.inner.hasKey(key)
  if result:
    val = move(t.inner.getOrQuit(key))
    shiftDel(t.inner, key)

func take*[K: Keyable, V: HasDefault](t: var OrderedTable[K, V]; key: K;
                          val: var V): bool {.inline.} =
  pop(t, key, val)

func clear*[K, V](t: var OrderedTable[K, V]) =
  t.inner.clear()

proc sort*[K: Keyable, V](t: var OrderedTable[K, V];
    cmp: proc (x, y: (K, V)): int; order = SortOrder.Ascending) =
  ## Sorts the dense insertion-order sequence. Lookups still work afterwards.
  algorithm.sort(t.inner.data, cmp, order)
  rebuildHashPart(t.inner)

iterator pairs*[K, V](t: OrderedTable[K, V]): (lent K, lent V) =
  for i in 0 ..< t.inner.data.len:
    yield (t.inner.data[i][0], t.inner.data[i][1])

iterator mpairs*[K, V](t: var OrderedTable[K, V]): (lent K, var V) =
  for i in 0 ..< t.inner.data.len:
    yield (t.inner.data[i][0], t.inner.data[i][1])

iterator keys*[K, V](t: OrderedTable[K, V]): lent K =
  for i in 0 ..< t.inner.data.len:
    yield t.inner.data[i][0]

iterator values*[K, V](t: OrderedTable[K, V]): lent V =
  for i in 0 ..< t.inner.data.len:
    yield t.inner.data[i][1]

iterator mvalues*[K, V](t: var OrderedTable[K, V]): var V =
  for i in 0 ..< t.inner.data.len:
    yield t.inner.data[i][1]

func `$`*[K: Stringable, V: Stringable](t: OrderedTable[K, V]): string =
  result = $t.inner

func `==`*[K: Keyable, V: Equatable](s, t: OrderedTable[K, V]): bool =
  ## Ordered equality: both the contents and the order must match.
  if s.inner.data.len != t.inner.data.len:
    return false
  for i in 0 ..< s.inner.data.len:
    if s.inner.data[i][0] != t.inner.data[i][0] or
        s.inner.data[i][1] != t.inner.data[i][1]:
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
