# OOM during a Table expansion through `[]=`.
#
# Under `-d:nimMaxHeap=1 -d:nimHardenOutOfMem` (see `nimony.args`), a full
# index can run out of room to grow. Every pair still needs a chain link.
#
# What this asserts is not WHERE the table stops -- that depends on the
# allocator -- but that whatever it ends up holding is consistent.
import std / [syncio, tables]

proc main() =
  var t = initTable[int, int]()
  for i in 0 ..< 200_000:
    t[i] = i * 2

  # The budget refused an expansion, so the table is short of what was asked.
  echo "stopped short: ", t.len < 200_000
  echo "not empty: ", t.len > 0

  # Everything it reports holding must be findable and correct. `pairs` walks
  # `data` directly; `hasKey`/`getOrDefault` go through the index (or the linear
  # fallback when there is none), so agreement between them is the real check.
  var walked = 0
  var missing = 0
  var wrong = 0
  for k, v in t.pairs:
    inc walked
    if v != k * 2: inc wrong
    if not t.hasKey(k): inc missing
    if t.getOrDefault(k, -1) != k * 2: inc wrong
  echo "walked all: ", walked == t.len
  echo "none missing: ", missing == 0
  echo "none wrong: ", wrong == 0

  # A key that was refused must read as absent rather than as a stale neighbour.
  echo "refused key absent: ", not t.hasKey(199_999)

  # Updating an existing key allocates nothing, so it must still work.
  t[0] = 99
  echo "update works: ", t.getOrDefault(0, -1) == 99
  echo "len unchanged by update: ", walked == t.len

  # Removing a row makes room for another pair without growing either seq.
  t.del(0)
  t[199_999] = 42
  echo "reuse after refusal: ", t.len == walked and not t.hasKey(0) and
    t.getOrDefault(199_999, -1) == 42

  echo "still running"

main()
