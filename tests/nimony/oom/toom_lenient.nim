# Tier 2 of `doc/internals/failure_modes.md`: outside a `.raises` routine a failed
# allocation has no error channel, so the caller simply receives the `nil`. What
# the compiler still owes is that the CONSTRUCTION itself does not fault -- it
# guards the `rc` and payload stores it generates -- because a construction that
# died before returning would leave nothing to check.
#
# This module is `lenientnils`, so the prover demands nothing and checking is
# voluntary. Here it is taken up; a module that declines it gets a segfault on the
# first dereference, which is Nim 2's behaviour and is deliberately not asserted
# by a test (a signal's exit status says far less than this does).
{.feature: "lenientnils".}

import std / [assertions, syncio]

type Node = ref object
  data: array[64, int]

proc checkAllocEdgeCases() =
  # Overflow / negative bounds guards
  assert alloc(high(int)) == nil
  assert alloc0(high(int)) == nil
  assert alloc(high(int) - 15) == nil
  assert alloc(-1) == nil
  assert alloc0(-1) == nil

  # `newSeq` overflow sentinel (`memSizeInBytes` -> `high(int)`) fails cleanly
  let hugeSeq = newSeq[int](high(int) div 4)
  assert hugeSeq.len == 0

  # `dealloc(nil)`, `realloc(nil, 0)`, and `allocatedSize(nil)` are safe no-ops
  dealloc(nil)
  assert realloc(nil, 0) == nil
  assert allocatedSize(nil) == 0

  # `alloc(0)` and `alloc0(0)` return distinct `MemAlign`-sized cells and free cleanly
  let p0 = alloc(0)
  let p1 = alloc(0)
  let z0 = alloc0(0)
  let z1 = alloc0(0)
  assert p0 != nil and p1 != nil and z0 != nil and z1 != nil
  assert p0 != p1
  assert z0 != z1
  assert p0 != z0
  assert allocatedSize(p0) >= 16
  assert allocatedSize(z0) >= 16
  dealloc(p0)
  dealloc(p1)
  dealloc(z0)
  dealloc(z1)

  # Reallocating an allocation after zero-size deallocs still works cleanly
  let r0 = alloc(0)
  assert r0 != nil
  assert realloc(r0, 0) == nil

proc main() =
  checkAllocEdgeCases()
  var keep: seq[Node] = @[]
  var sawNil = false
  for i in 0 ..< 100_000:
    let n = Node(data: default(array[64, int]))
    if n == nil:
      # The budget refused it. Reaching this line at all is the point: the
      # construction returned instead of faulting partway through.
      sawNil = true
      break
    keep.add n
  echo "construction returned nil: ", sawNil
  echo "kept some: ", keep.len > 0
  # The nils never entered `keep`, so everything in it is still usable.
  if keep.len > 0:
    echo "last is live: ", keep[keep.len-1].data[0] == 0
  echo "still running"

main()
