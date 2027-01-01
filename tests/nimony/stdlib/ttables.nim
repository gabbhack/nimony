import std/[hashes, assertions, tables, algorithm, deques]

var hashCalls = 0

type
  ProbeKey = object
    value: int

func hash(k: ProbeKey): Hash =
  {.cast(noSideEffect).}:
    {.cast(assumeSync).}:
      inc hashCalls
  Hash(k.value)

func `==`(a, b: ProbeKey): bool =
  a.value == b.value

func pairCmp(x, y: (string, int)): int =
  if x[0] < y[0]: -1
  elif x[0] > y[0]: 1
  else: 0

block:
  # The size argument is a capacity hint; the table still starts empty.
  var t = initTable[int, string](0)
  assert t.len == 0
  t[1] = "one"
  assert t.getOrQuit(1) == "one"

  var reserved = initTable[int, int](64)
  assert reserved.len == 0
  for i in 0 ..< 64:
    reserved[i] = i
  assert reserved.len == 64
  assert reserved.getOrQuit(63) == 63

block:
  var t = initTable[int, int]()
  assert not t.contains(123)
  assert not t.hasKey(123)
  assert t.getOrDefault(123) == 0
  assert t.len == 0
  t[123] = 321
  try:
    assert t.len == 1
    assert t.contains(123)
    assert t.hasKey(123)
    assert t.getOrDefault(123) == 321
    assert t[123] == 321
    assert t.mgetOrPut(123, -1) == 321
    inc t[123]
    assert t[123] == 322
    assert t.mgetOrPut(456, 654) == 654
    assert t.len == 2
    assert t.contains(456)
    assert t.hasKey(456)
    assert t.getOrDefault(456) == 654
    assert t[456] == 654
  except:
    assert false


  let HC123 = (1 shl 31) + 123  # Hash collision to '123'
  assert not t.contains(HC123)
  assert t.getOrDefault(HC123) == 0

block:
  const Max = 1000

  var t = initTable[int, int]()
  for i in 1 ..< Max:
    t[i] = -i
  assert t.len == (Max - 1)
  for i in 1 ..< Max:
    try:
      assert t[i] == -i
    except:
      assert false

  for k, v in t.pairs:
    assert k == -v
    assert t.contains(k)
    assert not t.contains(-k)
    assert t.getOrDefault(k) == v
  assert t.mgetOrPut(12, 0) == -12

  assert t.len == (Max - 1)
  assert not t.contains(0)

  for k, v in t.mpairs:
    v = -v
    assert k == v

  for k, v in t.pairs:
    assert k == v

block:
  # Deletion moves the last pair into the gap and repairs the index.
  var t = initTable[int, int]()
  for i in 0 ..< 12:
    t[i] = i * 10
  t.del(5)
  assert not t.hasKey(5)
  for i in [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11]:
    assert t.getOrQuit(i) == i * 10
  var val = 0
  assert t.pop(6, val)
  assert val == 60
  assert not t.hasKey(6)
  assert t.getOrQuit(11) == 110

block:
  # Tiny OrderedTables do not call `hash` at all; the fifth insertion builds the index.
  hashCalls = 0
  var t = initOrderedTable[ProbeKey, int]()
  for i in 0 ..< 4:
    t[ProbeKey(value: i)] = i
  assert hashCalls == 0
  assert t.getOrQuit(ProbeKey(value: 2)) == 2
  assert hashCalls == 0

  t[ProbeKey(value: 4)] = 4
  assert hashCalls == 5 # four indexed entries plus the new key
  assert t.getOrQuit(ProbeKey(value: 0)) == 0
  assert hashCalls > 5

block:
  # Small SwissTable: single group holds up to eight entries, updates, deletes,
  # reuses slots, and grows cleanly.
  var t = initTable[int, string]()
  t[3] = "three"
  t[1] = "one"
  t[2] = "two"
  t[4] = "four"
  assert t.len == 4
  assert t.getOrQuit(1) == "one"
  assert t.getOrQuit(2) == "two"
  assert t.getOrQuit(3) == "three"
  assert t.getOrQuit(4) == "four"

  t.del(1)
  assert not t.hasKey(1) and t.len == 3
  t[1] = "ONE"
  assert t.getOrQuit(1) == "ONE" and t.len == 4

  for k in 5 .. 12:
    t[k] = $k
  assert t.len == 12
  for k in [1, 2, 3, 4, 5, 8, 9, 12]:
    assert t.hasKey(k)
  assert t.getOrQuit(5) == "5"
  assert t.getOrQuit(1) == "ONE"

block:
  # OrderedTable value semantics.
  var t = initOrderedTable[string, int]()
  t["b"] = 2
  t["a"] = 1
  t["c"] = 3
  assert t.len == 3
  assert t.getOrQuit("b") == 2
  assert t.getOrDefault("missing") == 0
  assert t.getOrDefault("missing", -1) == -1

  var seen: seq[string] = @[]
  for k in t.keys:
    seen.add k
  assert seen == @["b", "a", "c"]

  assert not t.hasKeyOrPut("d", 4)
  assert t.hasKeyOrPut("d", 5)
  assert t.getOrQuit("d") == 4
  assert t.mgetOrPut("e", 5) == 5
  t.mgetOrPut("e", 6) = 7
  assert t.getOrQuit("e") == 7

  var val = 0
  assert not t.pop("missing", val)
  assert val == 0
  assert t.pop("b", val)
  assert val == 2
  assert not t.hasKey("b")
  assert t.take("a", val)
  assert val == 1

  seen = @[]
  for k in t.keys:
    seen.add k
  assert seen == @["c", "d", "e"]
  t.del("d")
  assert not t.hasKey("d")
  t.clear()
  assert t.len == 0
  assert t.mgetOrPut("f") == 0
  t.mgetOrPut("f") = 8
  assert t.getOrQuit("f") == 8

block:
  let t = [("a", 1), ("b", 2), ("a", 3)].toOrderedTable
  assert t.len == 2
  assert t.getOrQuit("a") == 3
  assert t.getOrQuit("b") == 2
  assert $t == """{"a": 3, "b": 2}"""

  let same = [("a", 3), ("b", 2)].toOrderedTable
  let reordered = [("b", 2), ("a", 3)].toOrderedTable
  assert t == same
  assert t != reordered

  var sorted = [("c", 3), ("a", 1), ("b", 2)].toOrderedTable
  sorted.sort(pairCmp)
  assert sorted == [("a", 1), ("b", 2), ("c", 3)].toOrderedTable
  sorted.sort(pairCmp, SortOrder.Descending)
  assert sorted == [("c", 3), ("b", 2), ("a", 1)].toOrderedTable
  assert sorted.getOrQuit("b") == 2

  var large = [("f", 6), ("a", 1), ("e", 5), ("b", 2), ("d", 4), ("c", 3)].toOrderedTable
  large.sort(pairCmp)
  assert large == [("a", 1), ("b", 2), ("c", 3), ("d", 4), ("e", 5), ("f", 6)].toOrderedTable
  assert large.getOrQuit("e") == 5
  var largeSeen: seq[string] = @[]
  for k in large.keys:
    largeSeen.add k
  assert largeSeen == @["a", "b", "c", "d", "e", "f"]

func intPairCmp(x, y: (int, int)): int =
  if x[0] < y[0]: -1
  elif x[0] > y[0]: 1
  else: 0

block:
  # Table equality is content based, not slot/insertion order based.
  var a = initTable[int, string]()
  var b = initTable[int, string]()
  a[1] = "one"
  a[2] = "two"
  a[3] = "three"
  b[3] = "three"
  b[1] = "one"
  b[2] = "two"
  assert a == b

  b[2] = "TWO"
  assert a != b

  let c = [("a", 1), ("b", 2), ("a", 3)].toTable
  assert c.len == 2
  assert c.getOrQuit("a") == 3
  assert c.getOrQuit("b") == 2

  # Equality also works once the open-addressed index is in use.
  var largeA = initTable[int, string]()
  var largeB = initTable[int, string]()
  for i in countdown(19, 0):
    largeA[i] = $i
  for i in 0 ..< 20:
    largeB[i] = $i
  assert largeA == largeB
  largeB[7] = "seven"
  assert largeA != largeB

  var d = initTable[string, int]()
  assert d.len == 0
  assert not d.hasKey("x")
  d["x"] = 1
  assert d.getOrQuit("x") == 1

block:
  # Deletion above the linear-scan threshold must rebuild the index and keep
  # later lookups and reinsertions consistent.
  var t = initTable[int, int]()
  for i in 0 ..< 200:
    t[i] = i * 3
  for i in 0 ..< 200:
    if i mod 2 == 0:
      t.del(i)
  assert t.len == 100
  for i in 0 ..< 200:
    if i mod 2 == 0:
      assert not t.hasKey(i)
    else:
      assert t.getOrDefault(i, -1) == i * 3
  for i in 0 ..< 200:
    if i mod 2 == 0:
      t[i] = -i
  for i in 0 ..< 200:
    assert t.hasKey(i)
    if i mod 2 == 0:
      assert t.getOrQuit(i) == -i
    else:
      assert t.getOrQuit(i) == i * 3

block:
  # A zero hash is normalized to a non-zero slot marker.
  var t = initTable[uint, int]()
  t[0'u] = 42
  assert t.hasKey(0'u)
  assert t.getOrQuit(0'u) == 42
  t.del(0'u)
  assert not t.hasKey(0'u)
  assert t.len == 0

block:
  # An ordered table keeps insertion order.
  var t = initOrderedTable[string, int]()
  t["b"] = 2
  t["a"] = 1
  var seen: seq[string] = @[]
  for k in t.keys:
    seen.add k
  assert seen == @["b", "a"]

  # Many entries exercise repeated enlarge and multi-pass merge sort.
  var large = initOrderedTable[int, int]()
  for i in countdown(99, 0):
    large[i] = i
  assert large.getOrQuit(50) == 50
  large.sort(intPairCmp)
  var expected = 0
  for k, v in large.pairs:
    assert k == expected
    assert v == expected
    inc expected
  assert expected == 100
  large.sort(intPairCmp, SortOrder.Descending)
  expected = 99
  for k, v in large.pairs:
    assert k == expected
    assert v == expected
    dec expected
  assert expected == -1

  large.del(50)
  assert not large.hasKey(50)
  assert large.getOrQuit(49) == 49
  assert large.getOrQuit(51) == 51
  assert large.len == 99

block:
  # CountTable counts, removes, queries and sorts.
  var t = initCountTable[string]()
  t.inc("a")
  t.inc("a")
  t.inc("b", 3)
  assert t["a"] == 2
  assert t["missing"] == 0
  assert t.len == 2
  assert t.hasKey("b")
  assert not t.hasKey("c")

  let big = t.largest()
  assert big[0] == "b"
  assert big[1] == 3
  let small = t.smallest()
  assert small[0] == "a"
  assert small[1] == 2

  t["b"] = 0
  assert not t.hasKey("b")
  assert t.len == 1
  t.del("a")
  assert t.len == 0

  # emptied slots (deleted, cleared) are reused correctly
  for i in 0 ..< 40: t.inc($i, i + 1)
  for i in countup(0, 39, 2): t.del($i)
  assert t.len == 20
  for i in 0 ..< 40: assert t[$i] == (if i mod 2 == 0: 0 else: i + 1)
  t.clear()
  assert t.len == 0 and t["1"] == 0
  t.inc("1")
  assert t["1"] == 1 and t.len == 1

  let c = toCountTable(["x", "y", "x", "z", "x"])
  assert c["x"] == 3
  assert c["y"] == 1
  assert c["z"] == 1
  assert c.len == 3

  var sorted = toCountTable(["low", "mid", "mid", "high", "high", "high"])
  sorted.sort(SortOrder.Ascending)
  var counts: seq[int] = @[]
  for k, v in sorted.pairs:
    counts.add v
  assert counts == @[1, 2, 3]

  var merged = toCountTable(["a", "b"])
  merged.merge(sorted)
  assert merged["a"] == 1
  assert merged["b"] == 1
  assert merged["low"] == 1
  assert merged["high"] == 3

block:
  # CountTable smallest/largest with negative counts and zeroed removals.
  var neg = initCountTable[string]()
  neg.inc("alpha", -5)
  neg.inc("beta", -2)
  neg.inc("gamma", -9)
  assert neg.len == 3
  assert neg.smallest() == ("gamma", -9)
  assert neg.largest() == ("beta", -2)

  # Single negative entry surrounded by empty slots (including cleared string slots).
  neg.inc("alpha", 5)
  neg.inc("gamma", 9)
  assert not neg.hasKey("alpha")
  assert not neg.hasKey("gamma")
  assert neg.len == 1
  assert neg.smallest() == ("beta", -2)
  assert neg.largest() == ("beta", -2)

  # Mixed negative and positive counts, then removing extremes by incrementing to 0.
  var mixed = initCountTable[string]()
  mixed.inc("minNeg", -10)
  mixed.inc("midNeg", -3)
  mixed.inc("smallPos", 2)
  mixed.inc("maxPos", 7)
  assert mixed.smallest() == ("minNeg", -10)
  assert mixed.largest() == ("maxPos", 7)

  mixed.inc("minNeg", 10)
  assert not mixed.hasKey("minNeg")
  assert mixed.len == 3
  assert mixed.smallest() == ("midNeg", -3)
  assert mixed.largest() == ("maxPos", 7)

  mixed.inc("maxPos", -7)
  mixed.inc("smallPos", -2)
  assert mixed.len == 1
  assert mixed.smallest() == ("midNeg", -3)
  assert mixed.largest() == ("midNeg", -3)

type
  ClumpKey = object
    value: int

func hash(k: ClumpKey): Hash = Hash(k.value mod 7)
func `==`(a, b: ClumpKey): bool = a.value == b.value

block:
  # Swap-remove with long, overlapping, wrapping probe runs: seven home
  # slots for hundreds of keys. Every deletion shifts entries back into the
  # gap; the table must agree with a reference after each step.
  var t = initTable[ClumpKey, int]()
  var o = initOrderedTable[ClumpKey, int]()
  var present = newSeq[bool](300)
  var order: seq[int] = @[]
  var x = 12345
  for step in 0 ..< 3000:
    x = (x * 1103515245 + 12345) and 0x7fffffff
    let k = x mod 300
    if present[k] and (x shr 9) mod 3 != 0:
      t.del(ClumpKey(value: k))
      o.del(ClumpKey(value: k))
      present[k] = false
      var i = 0
      while order[i] != k: inc i
      order.delete(i)
    else:
      if not present[k]: order.add k
      t[ClumpKey(value: k)] = k * 2
      o[ClumpKey(value: k)] = k * 2
      present[k] = true
    if step mod 97 == 0 or step == 2999:
      var n = 0
      for i in 0 ..< 300:
        assert t.hasKey(ClumpKey(value: i)) == present[i]
        assert o.hasKey(ClumpKey(value: i)) == present[i]
        if present[i]:
          assert t.getOrQuit(ClumpKey(value: i)) == i * 2
          inc n
      assert t.len == n and o.len == n
      var seen: seq[int] = @[]
      for k, v in o.pairs: seen.add k.value
      assert seen == order
  var v = 0
  for i in 0 ..< 300:
    if present[i]:
      assert t.pop(ClumpKey(value: i), v) and v == i * 2
      assert o.pop(ClumpKey(value: i), v) and v == i * 2
  assert t.len == 0 and o.len == 0

type
  CollisionKey = object
    id: int

func hash(x: CollisionKey): Hash = 0
func `==`(a, b: CollisionKey): bool = a.id == b.id

block:
  # All-colliding keys across multiple groups, tombstone reuse, and clear.
  var t = Table[CollisionKey, int]()
  for i in 0 ..< 28: t[CollisionKey(id: i)] = i * 10
  for i in 0 ..< 8: t.del(CollisionKey(id: i))
  assert not t.hasKey(CollisionKey(id: 0))
  var cleared = t
  cleared.clear()
  cleared.clear()
  assert not cleared.hasKeyOrPut(CollisionKey(id: 27), 270)
  assert cleared.len == 1 and cleared.getOrQuit(CollisionKey(id: 27)) == 270
  assert t.hasKeyOrPut(CollisionKey(id: 27), 999)
  assert t.getOrQuit(CollisionKey(id: 27)) == 270 and t.len == 20
  for i in 8 ..< 28: assert t.getOrQuit(CollisionKey(id: i)) == i * 10
  for i in 0 ..< 8: assert not t.hasKeyOrPut(CollisionKey(id: i), i * 10)
  assert t.len == 28
  for i in 0 ..< 500:
    t.del(CollisionKey(id: i))
    t[CollisionKey(id: i + 28)] = (i + 28) * 10
  var seen: set[uint8] = {}
  for k, v in t.pairs:
    assert k.id >= 500 and k.id < 528 and v == k.id * 10
    seen.incl uint8(k.id - 500)
  assert card(seen) == 28 and t.len == 28
  t.clear()
  assert t.len == 0 and not t.hasKey(CollisionKey(id: 501))
  assert not t.hasKeyOrPut(CollisionKey(id: 501), 1)

block:
  # Copy hooks must accept a moved-from table as source or destination,
  # including dead slots initialized via `=wasMoved` in uninitialized storage.
  var t = initTable[int, string]()
  for i in 0 ..< 3: t[i] = $i
  `=destroy`(t)
  `=wasMoved`(t)
  var dup = `=dup`(t)
  var dest = initTable[int, string]()
  dest[2] = "two"
  `=copy`(dest, t)
  assert dup.len == 0 and dest.len == 0
  dup[42] = "answer"
  assert dup.len == 1 and dup.getOrQuit(42) == "answer"
  `=copy`(t, dup)
  assert t.len == 1 and t.getOrQuit(42) == "answer"

  var d = initDeque[Table[int, string]]()
  d.addLast dup
  var dCopy = d
  assert dCopy.len == 1 and dCopy[0].len == 1 and dCopy[0].getOrQuit(42) == "answer"

type
  RefKey = ref object
    id: int
  RefVal = ref object
    tag: int

func hash(k: RefKey): Hash =
  if k.id mod 2 == 0: 0'u else: high(uint)

block:
  # Keys and values without HasDefault must be owned only by live slots.
  let k0 = RefKey(id: 0)
  let v0 = RefVal(tag: 10)
  let v1 = RefVal(tag: 20)
  var t = initTable[RefKey, RefVal]()
  t.del(k0)
  assertRc(k0, 0, "missing del")
  assert not t.hasKeyOrPut(k0, v0)
  assertRc(k0, 1, "inserted key")
  assertRc(v0, 1, "inserted val")
  assert t.hasKeyOrPut(k0, v1)
  assertRc(k0, 1, "hit key not duped")
  assertRc(v0, 1, "hit val kept")
  assertRc(v1, 0, "hit fallback val not duped")
  t[k0] = v1
  assertRc(v0, 0, "overwritten val released")
  assertRc(v1, 1, "new val owned")
  for i in 1 .. 100: t[RefKey(id: i)] = RefVal(tag: i)
  assertRc(k0, 1, "growth key")
  assertRc(v1, 1, "growth val")
  var copy = t
  assertRc(k0, 2, "copy key")
  assertRc(v1, 2, "copy val")
  var popped = v0
  assert t.pop(k0, popped)
  assert popped.tag == 20
  assertRc(k0, 1, "popped key released")
  assertRc(v1, 2, "popped val moved to caller")
  popped = v0
  assertRc(v1, 1, "caller dropped popped val")
  `=copy`(copy, copy)
  assertRc(k0, 1, "self-copy key")
  assertRc(v1, 1, "self-copy val")
  let kOther = RefKey(id: 200)
  let vOther = RefVal(tag: 200)
  var dest = initTable[RefKey, RefVal]()
  dest[kOther] = vOther
  `=copy`(dest, copy)
  assertRc(kOther, 0, "dest old key released")
  assertRc(vOther, 0, "dest old val released")
  assertRc(k0, 2, "dest copied key")
  assertRc(v1, 2, "dest copied val")
  `=copy`(dest, initTable[RefKey, RefVal]())
  assertRc(k0, 1, "dest cleared key")
  assertRc(v1, 1, "dest cleared val")
  copy.clear()
  assertRc(k0, 0, "cleared key")
  assertRc(v1, 0, "cleared val")

type
  RefCase = object
    case hasText: bool
    of false: item: RefKey
    of true: text: string

func hash(x: RefCase): Hash =
  case x.hasText
  of false: hash(x.item)
  of true: hash(x.text)

func `==`(a, b: RefCase): bool =
  if a.hasText != b.hasText: return false
  case a.hasText
  of false: a.item == b.item
  of true: a.text == b.text

block:
  # Case objects without HasDefault as both keys and values.
  let k1 = RefKey(id: 1)
  let k2 = RefKey(id: 2)
  let v1 = RefKey(id: 10)
  let v2 = RefKey(id: 20)
  var t = initTable[RefCase, RefCase]()
  t[RefCase(hasText: false, item: k1)] = RefCase(hasText: false, item: v1)
  for i in 0 ..< 40:
    t[RefCase(hasText: true, text: "k-" & $i)] = RefCase(hasText: true, text: "v-" & $i)
  assertRc(k1, 1, "case key grown")
  assertRc(v1, 1, "case val grown")
  var copy = t
  assertRc(k1, 2, "case key dup")
  assertRc(v1, 2, "case val dup")
  var dest = initTable[RefCase, RefCase]()
  dest[RefCase(hasText: false, item: k2)] = RefCase(hasText: false, item: v2)
  `=copy`(dest, t)
  assertRc(k2, 0, "case dest old key released")
  assertRc(v2, 0, "case dest old val released")
  assertRc(k1, 3, "case dest copied key")
  assertRc(v1, 3, "case dest copied val")
  block:
    assert dest.hasKey(RefCase(hasText: false, item: k1))
    assert not dest.hasKey(RefCase(hasText: false, item: k2))
    t.del(RefCase(hasText: false, item: k1))
  assertRc(k1, 2, "case key deleted")
  assertRc(v1, 2, "case val deleted")
  copy.clear()
  dest.clear()
  assertRc(k1, 0, "case key cleared")
  assertRc(v1, 0, "case val cleared")

type
  MoveOnly = object
    id: int

func `=copy`(dest: var MoveOnly; src: MoveOnly) {.error.}
func `=dup`(src: MoveOnly): MoveOnly {.error.}
func hash(x: MoveOnly): Hash = hash(x.id)
func `==`(a, b: MoveOnly): bool = a.id == b.id

proc testMoveOnlyTable() =
  var t = initTable[MoveOnly, MoveOnly]()
  for i in 0 ..< 25:
    t[MoveOnly(id: i)] = MoveOnly(id: i * 10)
  assert t.len == 25
  assert t.getOrQuit(MoveOnly(id: 7)).id == 70
  t.mgetOrPut(MoveOnly(id: 7), MoveOnly(id: 999)).id = 77
  assert t.getOrQuit(MoveOnly(id: 7)).id == 77
  var outVal = MoveOnly(id: -1)
  assert t.pop(MoveOnly(id: 7), outVal) and outVal.id == 77
  assert not t.hasKey(MoveOnly(id: 7)) and t.len == 24
  t.del(MoveOnly(id: 0))
  assert not t.hasKey(MoveOnly(id: 0)) and t.len == 23
  var t2 = ensureMove t
  assert t2.len == 23 and t2.getOrQuit(MoveOnly(id: 24)).id == 240

testMoveOnlyTable()
