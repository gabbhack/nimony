import std/[assertions, hashes, tables]

# `const t: Table[K, V] = expr` flows through the same path as const
# seqs: the sub-compile runs the expression for real (allocating with
# the system allocator), then the `ptr UncheckedArray[T]` fields of the
# resulting Table's two seqs (`data`, `hashes`) get serialised via the
# ptr-to-nif rule as `(addr (aconstr (uarray T) …))`. Hexer's nifcgen
# hoists each aconstr to an anonymous module-level static array.
#
# Two things that the seq tests don't exercise but this one does:
#   1. Element types that are themselves objects (HashEntry, which is
#      *private* in tables.nim — kept-as-Symbol rewrite in exprexec
#      lets the sub-compile resolve it without a re-export).
#   2. Recursive annotation through `(addr (aconstr (uarray T) …))`:
#      `annotateConstantType` recurses element-wise so each inner
#      oconstr (e.g. HashEntry instances) gets its type slot normalised
#      to a Symbol — sem rejects oconstrs with inline `(object …)` slots.

func makeIt(): Table[string, int] =
  result = initTable[string, int]()
  result["a"] = 1
  result["b"] = 2
  result["c"] = 3

const t: Table[string, int] = makeIt()

assert t.len == 3
assert t.getOrDefault("a", -1) == 1
assert t.getOrDefault("b", -1) == 2
assert t.getOrDefault("c", -1) == 3
assert t.getOrDefault("missing", -1) == -1
assert t.contains("a")
assert not t.contains("missing")

# An empty Table also goes through the path (both seqs empty, so each
# anonArr static is a zero-length array).
const empty: Table[string, int] = initTable[string, int]()
assert empty.len == 0
assert not empty.contains("anything")

func makeBig(): Table[string, int] =
  result = initTable[string, int]()
  for i in 0 ..< 6:
    result[$i] = i

# More than one group also serialises multi-group SwissTable storage.
const big: Table[string, int] = makeBig()
assert big.len == 6
assert big.getOrDefault("3", -1) == 3
assert not big.contains("missing")

func makeMultiGroup(): Table[string, int] =
  result = initTable[string, int]()
  for i in 0 ..< 25:
    result["k" & $i] = i * 3

const multi: Table[string, int] = makeMultiGroup()
assert multi.len == 25
for i in 0 ..< 25:
  assert multi.getOrDefault("k" & $i, -1) == i * 3
assert not multi.hasKey("missing")

# Case objects with a non-zero enum discriminant must serialize cleanly even
# when dead TableGroup slots hold zeroed discriminant bytes.
type
  Kind = enum kA = 1, kB = 2
  CaseVal = object
    case kind: Kind
    of kA: a: int
    of kB: b: int

const caseTab = toTable([(1, CaseVal(kind: kA, a: 10)), (2, CaseVal(kind: kB, b: 20))])
assert caseTab.len == 2
assert caseTab.getOrQuit(1).kind == kA and caseTab.getOrQuit(1).a == 10
assert caseTab.getOrQuit(2).kind == kB and caseTab.getOrQuit(2).b == 20

# Non-zero-based enum keys with deleted slots and `=dup` must keep slot
# positions aligned with `ctrl`.
type Color = enum Red = 1, Green = 2, Blue = 3
func hash(c: Color): Hash = hash(ord(c))

func makeColors(): Table[Color, int] =
  var a = initTable[Color, int]()
  a[Red] = 10
  a[Green] = 20
  a[Blue] = 30
  a.del(Red)
  result = a
  assert a.len == 2

const colors = makeColors()
assert colors.len == 2
assert not colors.hasKey(Red)
assert colors.hasKey(Green) and colors.getOrQuit(Green) == 20
assert colors.hasKey(Blue) and colors.getOrQuit(Blue) == 30
