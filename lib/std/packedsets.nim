#
#
#            Nimony's Runtime Library
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "copying.txt", included in this
#    distribution, for details about the copyright.
#

## The `packedsets` module implements an efficient set of `Ordinal` values as a
## `sparse bit set`:idx:. Values that cluster -- symbol ids, file ids, node
## positions -- cost about one bit each, while values far apart cost one small
## block each.
##
## Unlike `HashSet` no `hash` is required of the element type: the element's
## *ordinal value* is the bit index. That is exactly what `Ordinal` gives us --
## `int(x)` to find the bit and `A(i)` to hand the element back out of `items`
## -- so `Ordinal` is the constraint, and it is enough to typecheck every body
## here up front. Routines needing more say so: `$` also asks for `Stringable`.
##
## See also
## ========
## * `sets module <sets.html>`_ for general hash sets
## * `intsets module <intsets.html>`_ for the non-generic `int` case

import tables, bitops

const
  UIntSize = when defined(cpu16): 16'u
             elif defined(cpu32): 32'u
             else: 64'u
  TrunkSize = 8'u
  BitsPerTrunk = TrunkSize * UIntSize
    ## Values falling into the same block of `BitsPerTrunk` share one `Trunk`.

type
  Trunk = object
    a: array[TrunkSize, uint]

  PackedSet*[A: Ordinal] = object ## A sparse bit set over an ordinal type.
    t: Table[uint, Trunk]

func split(x: uint): (uint, uint, int) {.inline.} =
  ## `x` split into (trunk key, word within the trunk, bit within the word).
  (x div BitsPerTrunk, (x mod BitsPerTrunk) div UIntSize, int(x mod UIntSize))

func bitPos[A: Ordinal](key: A): uint {.inline.} =
  ## The element's bit position. `cast` rather than a conversion so that a
  ## negative ordinal (`PackedSet[int]`) wraps into the upper half of the
  ## address space instead of producing a negative index.
  cast[uint](int(key))

func countBits(x: uint): int {.inline.} =
  when UIntSize == 64'u:
    countBits64(uint64(x))
  else:
    countBits32(uint32(x))

func isEmptyTrunk(tr: Trunk): bool {.inline.} =
  var acc = 0'u
  for b in 0'u ..< TrunkSize:
    acc = acc or tr.a[b]
  result = acc == 0'u

func orTrunk(dst: var Trunk; src: Trunk) {.inline.} =
  for b in 0'u ..< TrunkSize:
    dst.a[b] = dst.a[b] or src.a[b]

func subTrunk(dst: var Trunk; src: Trunk) {.inline.} =
  for b in 0'u ..< TrunkSize:
    dst.a[b] = dst.a[b] and not src.a[b]

func setBit(tr: var Trunk; b: uint; c: int): bool {.inline, requires: b < TrunkSize.} =
  ## Sets the bit and tells whether it was set already.
  result = (tr.a[b] and (1'u shl c)) != 0'u
  tr.a[b] = tr.a[b] or (1'u shl c)

func clearBit(tr: var Trunk; b: uint; c: int): bool {.inline, requires: b < TrunkSize.} =
  ## Clears the bit and tells whether it was clear already.
  result = (tr.a[b] and (1'u shl c)) == 0'u
  tr.a[b] = tr.a[b] and not (1'u shl c)

func initPackedSet*[A: Ordinal](): PackedSet[A] =
  ## Returns an empty `PackedSet[A]`.
  runnableExamples:
    let a = initPackedSet[int]()
    assert len(a) == 0

  PackedSet[A](t: initTable[uint, Trunk]())

func contains*[A: Ordinal](s: PackedSet[A]; key: A): bool =
  ## True if `key` is in `s`. This allows the usage of the `in` operator.
  runnableExamples:
    let a = toPackedSet([1, 3, 5])
    assert 3 in a
    assert 8 notin a

  let (a, b, c) = split(bitPos(key))
  let tr = s.t.getPtr(a)
  result = tr != nil and (tr.a[b] and (1'u shl c)) != 0'u

func incl*[A: Ordinal](s: var PackedSet[A]; key: A) =
  ## Includes `key` in `s`. Does nothing if it is already in there.
  runnableExamples:
    var a = initPackedSet[int]()
    a.incl(3)
    a.incl(3)
    assert len(a) == 1

  let (a, b, c) = split(bitPos(key))
  discard setBit(s.t.mgetOrPut(a, default(Trunk)), b, c)

func excl*[A: Ordinal](s: var PackedSet[A]; key: A) =
  ## Excludes `key` from `s`. Does nothing if it is not in there.
  runnableExamples:
    var a = toPackedSet([3])
    a.excl(3)
    a.excl(99)
    assert len(a) == 0

  let (a, b, c) = split(bitPos(key))
  # No `mgetOrPut`: excluding from a trunk that does not exist must not
  # allocate one.
  let idx = s.t.findIndex(a)
  if idx >= 0:
    discard clearBit(s.t.mvalAt(idx), b, c)

func containsOrIncl*[A: Ordinal](s: var PackedSet[A]; key: A): bool =
  ## Includes `key` in `s` and tells whether it was already in there.
  runnableExamples:
    var a = initPackedSet[int]()
    assert a.containsOrIncl(3) == false
    assert a.containsOrIncl(3) == true

  let (a, b, c) = split(bitPos(key))
  result = setBit(s.t.mgetOrPut(a, default(Trunk)), b, c)

func missingOrExcl*[A: Ordinal](s: var PackedSet[A]; key: A): bool =
  ## Excludes `key` from `s` and tells whether it was already missing.
  runnableExamples:
    var a = toPackedSet([5])
    assert a.missingOrExcl(5) == false
    assert a.missingOrExcl(5) == true

  let (a, b, c) = split(bitPos(key))
  let idx = s.t.findIndex(a)
  if idx >= 0:
    result = clearBit(s.t.mvalAt(idx), b, c)
  else:
    result = true

iterator items*[A: Ordinal](s: PackedSet[A]): A =
  ## Iterates over every element of `s`. Trunks come out in insertion order
  ## (nimony's `Table` keeps that order until a `del`, which `PackedSet` never
  ## does) and ascending within a trunk, so the traversal is reproducible
  ## across runs.
  for k, tr in s.t.pairs:
    let base = k * BitsPerTrunk
    for b in 0'u ..< TrunkSize:
      var word = tr.a[b]
      let wordBase = base + b * UIntSize
      while word != 0'u:
        let c = uint(trailingZeroBits(word))
        yield A(cast[int](wordBase + c))
        word = word and (word - 1'u)

func len*[A: Ordinal](s: PackedSet[A]): int =
  ## The number of elements in `s`.
  runnableExamples:
    let a = toPackedSet([1, 3, 5])
    assert len(a) == 3

  result = 0
  for tr in s.t.values:
    for b in 0'u ..< TrunkSize:
      result = result + countBits(tr.a[b])

func card*[A: Ordinal](s: PackedSet[A]): int {.inline.} =
  ## Alias for `len`: the [cardinality](https://en.wikipedia.org/wiki/Cardinality)
  ## of the set.
  len(s)

func clear*[A: Ordinal](s: var PackedSet[A]) =
  ## Resets `s` back to the empty set.
  runnableExamples:
    var a = toPackedSet([5, 7])
    clear(a)
    assert len(a) == 0

  s.t.clear()

func toPackedSet*[A: Ordinal](x: openArray[A]): PackedSet[A] =
  ## A new `PackedSet[A]` holding the elements of `x`; duplicates are removed.
  runnableExamples:
    let a = toPackedSet([5, 6, 7, 8, 8])
    assert len(a) == 4

  result = initPackedSet[A]()
  for item in items(x):
    result.incl item

func incl*[A: Ordinal](s: var PackedSet[A]; other: PackedSet[A]) =
  ## Includes every element of `other` in `s` -- the in-place `s + other`.
  runnableExamples:
    var a = toPackedSet([1])
    a.incl(toPackedSet([5]))
    assert len(a) == 2

  if addr(s) == addr(other):
    return
  for k, tr in other.t.pairs:
    if not isEmptyTrunk(tr):
      orTrunk(s.t.mgetOrPut(k, default(Trunk)), tr)

func excl*[A: Ordinal](s: var PackedSet[A]; other: PackedSet[A]) =
  ## Excludes every element of `other` from `s` -- the in-place `s - other`.
  runnableExamples:
    var a = toPackedSet([1, 5])
    a.excl(toPackedSet([5]))
    assert len(a) == 1

  if addr(s) == addr(other):
    s.clear()
    return
  if s.t.len <= other.t.len:
    for k, dst in s.t.mpairs:
      let otr = other.t.getPtr(k)
      if otr != nil:
        subTrunk(dst, otr[])
  else:
    for k, otr in other.t.pairs:
      if not isEmptyTrunk(otr):
        let idx = s.t.findIndex(k)
        if idx >= 0:
          subTrunk(s.t.mvalAt(idx), otr)

func union*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] =
  ## The union of `s1` and `s2`.
  if s1.t.len == 0:
    return s2
  result = s1
  incl(result, s2)

func intersection*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] =
  ## The intersection of `s1` and `s2`.
  result = initPackedSet[A]()
  if s1.t.len <= s2.t.len:
    for k, tr1 in s1.t.pairs:
      let tr2 = s2.t.getPtr(k)
      if tr2 != nil:
        var tmp = default(Trunk)
        var acc = 0'u
        for b in 0'u ..< TrunkSize:
          let w = tr1.a[b] and tr2.a[b]
          tmp.a[b] = w
          acc = acc or w
        if acc != 0'u:
          result.t[k] = tmp
  else:
    for k, tr2 in s2.t.pairs:
      let tr1 = s1.t.getPtr(k)
      if tr1 != nil:
        var tmp = default(Trunk)
        var acc = 0'u
        for b in 0'u ..< TrunkSize:
          let w = tr1.a[b] and tr2.a[b]
          tmp.a[b] = w
          acc = acc or w
        if acc != 0'u:
          result.t[k] = tmp

func difference*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] =
  ## The difference of `s1` and `s2`: everything in `s1` that is not in `s2`.
  result = initPackedSet[A]()
  for k, tr1 in s1.t.pairs:
    let tr2 = s2.t.getPtr(k)
    if tr2 == nil:
      if not isEmptyTrunk(tr1):
        result.t[k] = tr1
    else:
      var tmp = default(Trunk)
      var acc = 0'u
      for b in 0'u ..< TrunkSize:
        let w = tr1.a[b] and not tr2.a[b]
        tmp.a[b] = w
        acc = acc or w
      if acc != 0'u:
        result.t[k] = tmp

func symmetricDifference*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] =
  ## Everything that is in exactly one of `s1` and `s2`.
  result = initPackedSet[A]()
  for k, tr1 in s1.t.pairs:
    let tr2 = s2.t.getPtr(k)
    if tr2 == nil:
      if not isEmptyTrunk(tr1):
        result.t[k] = tr1
    else:
      var tmp = default(Trunk)
      var acc = 0'u
      for b in 0'u ..< TrunkSize:
        let w = tr1.a[b] xor tr2.a[b]
        tmp.a[b] = w
        acc = acc or w
      if acc != 0'u:
        result.t[k] = tmp
  for k, tr2 in s2.t.pairs:
    if not s1.t.hasKey(k) and not isEmptyTrunk(tr2):
      result.t[k] = tr2

func `+`*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] {.inline.} =
  ## Alias for `union`.
  union(s1, s2)

func `*`*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] {.inline.} =
  ## Alias for `intersection`.
  intersection(s1, s2)

func `-`*[A: Ordinal](s1, s2: PackedSet[A]): PackedSet[A] {.inline.} =
  ## Alias for `difference`.
  difference(s1, s2)

func disjoint*[A: Ordinal](s1, s2: PackedSet[A]): bool =
  ## True if `s1` and `s2` have no element in common.
  runnableExamples:
    assert disjoint(toPackedSet([1, 2]), toPackedSet([3, 4]))
    assert not disjoint(toPackedSet([1, 2]), toPackedSet([2, 3]))

  if s1.t.len <= s2.t.len:
    for k, tr1 in s1.t.pairs:
      let tr2 = s2.t.getPtr(k)
      if tr2 != nil:
        for b in 0'u ..< TrunkSize:
          if (tr1.a[b] and tr2.a[b]) != 0'u:
            return false
  else:
    for k, tr2 in s2.t.pairs:
      let tr1 = s1.t.getPtr(k)
      if tr1 != nil:
        for b in 0'u ..< TrunkSize:
          if (tr1.a[b] and tr2.a[b]) != 0'u:
            return false
  return true

func `<=`*[A: Ordinal](s1, s2: PackedSet[A]): bool =
  ## True if `s1` is a subset of `s2` (`s1` may equal `s2`).
  for k, tr1 in s1.t.pairs:
    let tr2 = s2.t.getPtr(k)
    if tr2 == nil:
      if not isEmptyTrunk(tr1):
        return false
    else:
      for b in 0'u ..< TrunkSize:
        if (tr1.a[b] and not tr2.a[b]) != 0'u:
          return false
  return true

func `<`*[A: Ordinal](s1, s2: PackedSet[A]): bool =
  ## True if `s1` is a *proper* subset of `s2`.
  var strict = false
  var matched = 0
  for k, tr1 in s1.t.pairs:
    let tr2 = s2.t.getPtr(k)
    if tr2 == nil:
      if not isEmptyTrunk(tr1):
        return false
    else:
      inc matched
      for b in 0'u ..< TrunkSize:
        if (tr1.a[b] and not tr2.a[b]) != 0'u:
          return false
        if tr1.a[b] != tr2.a[b]:
          strict = true
  if strict:
    return true
  if matched == s2.t.len:
    return false
  for k, tr2 in s2.t.pairs:
    if not s1.t.hasKey(k) and not isEmptyTrunk(tr2):
      return true
  return false

func `==`*[A: Ordinal](s1, s2: PackedSet[A]): bool =
  ## True if both sets hold the same elements.
  runnableExamples:
    assert toPackedSet([1, 2]) == toPackedSet([2, 1, 2])

  var matched = 0
  for k, tr1 in s1.t.pairs:
    let tr2 = s2.t.getPtr(k)
    if tr2 == nil:
      if not isEmptyTrunk(tr1):
        return false
    else:
      inc matched
      for b in 0'u ..< TrunkSize:
        if tr1.a[b] != tr2.a[b]:
          return false
  if matched == s2.t.len:
    return true
  for k, tr2 in s2.t.pairs:
    if not s1.t.hasKey(k) and not isEmptyTrunk(tr2):
      return false
  return true

func `$`*[A: Ordinal and Stringable](s: PackedSet[A]): string =
  ## Renders `s` as `{a, b, c}`. Needs `$` of the element type on top of the
  ## `Ordinal`-ness the container itself requires.
  runnableExamples:
    assert $toPackedSet([1, 2, 3]) == "{1, 2, 3}"

  result = "{"
  for key in items(s):
    if result.len > 1: result.add ", "
    result.add $key
  result.add "}"
