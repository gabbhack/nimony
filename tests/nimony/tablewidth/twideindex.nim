# The test build uses one-byte positions. An index with 128 buckets fits,
# but a full 256-bucket index would wrap its last position to zero.
import std/[assertions, hashes, tables]

type Key = object
  id: int

var calls = 0

func hash(k: Key): Hash =
  {.cast(noSideEffect).}:
    {.cast(assumeSync).}:
      inc calls
  Hash(k.id mod 97) # Include collisions before and after the transition.

func `==`(a, b: Key): bool = a.id == b.id

proc refuseGrowth(t: var Table[Key, int]) =
  # Exhaust the 1 MiB heap in blocks the size of the next index. The
  # pre-reserved pair sequence still has room for the pending key.
  const bytes = 256 * 4 * sizeof(uint)
  var blocks = newSeq[seq[byte]](1024 * 1024 div bytes)
  for i in 0 ..< blocks.len:
    blocks[i] = newSeq[byte](bytes)
    if blocks[i].len == 0: break
  t[Key(id: 128)] = 128
  assert t.len == 128 and not t.hasKey(Key(id: 128))
  for i in 0 ..< 128: assert t.getOrQuit(Key(id: i)) == i
  assert blocks[0].len == bytes

var t = initTable[Key, int](129)
for i in 0 ..< 128: t[Key(id: i)] = i
refuseGrowth(t)
let compact = t
calls = 0
t[Key(id: 128)] = 128
assert calls == 129 # Recompute the full hashes once.
for i in 129 ..< 513: t[Key(id: i)] = i
assert calls == 513 # Subsequent growth uses the wide cache.
let wide = t
for i in 0 ..< 128:
  assert compact.getOrQuit(Key(id: i)) == i
  t.del Key(id: i)
for i in 0 ..< 513:
  assert wide.getOrQuit(Key(id: i)) == i
  assert t.getOrDefault(Key(id: i), -1) == (if i < 128: -1 else: i)
t.clear()
for i in 0 ..< 129: t[Key(id: i)] = i
assert t.len == 129 and t.getOrQuit(Key(id: 128)) == 128
