# The 1 MiB heap refuses growth. Existing entries, copy hooks, and drained
# tombstone reclamation must remain consistent.
import std/[assertions, hashes, tables]

var oomCount = 0
proc onOom(sz: int) {.nimcall.} =
  {.cast(assumeSync).}:
    inc oomCount

setOomHandler(onOom)

var dest = initTable[int, int]()
dest[-1] = -10
var t = initTable[int, int]()
var n = 0
while n < 200_000:
  t[n] = n * 2
  if not t.hasKey(n): break
  inc n

assert n > 0 and n < 200_000 and t.len == n
assert not t.hasKey(n) and not t.hasKey(-1)
for i in 0 ..< n: assert t.hasKeyOrPut(i, -1) and t.getOrQuit(i) == i * 2

# Self-assignment must not allocate or trigger oomHandler.
let oomBeforeSelf = oomCount
`=copy`(t, t)
assert oomCount == oomBeforeSelf
assert t.len == n and t.getOrQuit(0) == 0

# A refused copy must not report live entries without backing storage.
var copy = t
assert copy.len == 0 or copy.len == n
assert copy.hasKey(0) == (copy.len != 0)
`=copy`(dest, t)
assert dest.len == 1 and dest.getOrQuit(-1) == -10 and not dest.hasKey(0)
assert t.len == n and t.getOrQuit(0) == 0

# Succeeding copy into a non-empty destination replaces its contents.
var small = initTable[int, int]()
small[10] = 100
small[20] = 200
`=copy`(dest, small)
assert dest.len == 2 and not dest.hasKey(-1) and dest.getOrQuit(10) == 100 and dest.getOrQuit(20) == 200

for i in 0 ..< n:
  t.del(i)
  assert not t.hasKey(i)
assert t.len == 0
t[42] = 420
assert t.len == 1 and t.getOrQuit(42) == 420

# Release `t` and test draining a colliding table where every occupied group
# is 8/8 full, leaving `count == 0` with `used == n * (GroupSize - 1)` and
# backing storage larger than half the heap. Inserting into an empty group
# must reclaim in place instead of calling `rebuild`.
t = initTable[int, int]()
dest = initTable[int, int]()
small = initTable[int, int]()
copy = initTable[int, int]()

type Bucket = object
  g: int
  id: int
  pad1: int
  pad2: int

func hash(x: Bucket): Hash = Hash(x.g)
func `==`(a, b: Bucket): bool = a.g == b.g and a.id == b.id

var b = initTable[Bucket, int]()
var m = 0
while m < 200_000:
  b[Bucket(g: 0, id: m)] = m
  if not b.hasKey(Bucket(g: 0, id: m)): break
  inc m
assert m > 0 and m < 200_000 and b.len == m
for i in 0 ..< m:
  b.del(Bucket(g: 0, id: i))
assert b.len == 0
let oomBeforeDrainInsert = oomCount
for g in 1 ..< 200:
  let k = Bucket(g: g, id: 0)
  b[k] = g
  assert b.getOrQuit(k) == g
assert b.len == 199 and oomCount == oomBeforeDrainInsert
