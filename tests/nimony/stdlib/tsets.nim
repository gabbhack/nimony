import std/[assertions, hashes, sets]

block:
  var s = initHashSet[int]()
  assert not s.contains(1)
  assert not s.contains(2)
  s.incl 2
  assert not s.contains(1)
  assert s.contains(2)
  s.incl 3
  assert not s.contains(1)
  assert s.contains(2)
  assert s.contains(3)
  assert s.containsOrIncl(2)
  assert not s.containsOrIncl(5)
  assert s.containsOrIncl(5)
  s.excl 5
  assert not s.contains(5)
  assert not s.containsOrIncl(5)
  assert s.contains(5)

  var p = 1
  for i in items(s):
    p = p * i
  assert p == 30

block:
  var s = initHashSet[int](4)
  assert s.len == 0
  for i in 0 ..< 9: s.incl i
  assert s.len == 9
  for i in 0 ..< 9: assert not s.missingOrExcl(i)
  assert s.len == 0

type SetKey = ref object
  id: int

func hash(key: SetKey): Hash = Hash(key.id)

proc checkExclusion(n: int) =
  var s = initHashSet[SetKey]()
  let key = SetKey(id: 0)
  for i in 1 .. n: s.incl SetKey(id: i)
  s.excl key
  assertRc(key, 0, "excluding a missing key")
  s.incl key
  assertRc(key, 1, "included key")
  s.excl key
  assertRc(key, 0, "excluded key")
  assert s.len == n and key notin s
  s.incl key
  s.incl SetKey(id: n+1) # The last key will move into the gap.
  assert not s.missingOrExcl(key)
  assert s.missingOrExcl(key)
  assert s.len == n+1
  assertRc(key, 0, "missingOrExcl")

checkExclusion(0)
checkExclusion(12)

block: # OrderedSet
  var s = toOrderedSet(["c", "a", "b", "a"])
  assert s.len == 3
  assert $s == "{c, a, b}"
  assert "a" in s
  assert "x" notin s
  assert s.containsOrIncl("c")
  assert not s.containsOrIncl("d")
  assert s.missingOrExcl("x")
  assert not s.missingOrExcl("a")
  s.incl "a" # goes to the end after its removal
  assert $s == "{c, b, d, a}"
  for i, x in pairs(s):
    if i == 1: assert x == "b"
  assert s == toOrderedSet(["c", "b", "d", "a"])
  assert s != toOrderedSet(["a", "b", "c", "d"])
  s.excl "zz"
  s.incl toOrderedSet(["b", "e"])
  assert $s == "{c, b, d, a, e}"
  s.clear
  assert s.len == 0
  assert $s == "{}"

block: # OrderedSet past the linear scan, with removals
  var s = initOrderedSet[int]()
  for i in 0 ..< 100: s.incl 99 - i
  for i in 0 ..< 100:
    if i mod 3 != 0: s.excl i
  assert s.len == 34
  var last = 100
  for x in items(s):
    assert x mod 3 == 0 and x < last
    last = x
