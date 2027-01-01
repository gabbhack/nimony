import std/[assertions, deques]

# Compile-time evaluation (`exprexec` and `expreval`) must preserve out-of-range
# raw enum bit patterns (from `cast[E](raw)`, holey enum gaps, or dead slots in
# containers like `Deque`) instead of dropping tokens or crashing `nimsem`.

type
  Color = enum
    Red = 1
    Green = 2
    Blue = 3

  Holey = enum
    hA = 1
    hB = 4
    hC = 9

  Neg = enum
    nA = -5
    nB = -1

  SubColor = range[Red..Blue]
  DistColor = distinct Color

  Kind = enum
    kA = 1
    kB = 2

  CaseVal = object
    case kind: Kind
    of kA: a: int
    of kB: b: int

# 1. Dead slots in `Deque` with a non-zero enum discriminant `case` object.
func makeCaseDeque(): Deque[CaseVal] =
  result = initDeque[CaseVal](4)
  result.addLast(CaseVal(kind: kA, a: 10))
  result.addLast(CaseVal(kind: kB, b: 20))

const caseDeq = makeCaseDeque()
assert caseDeq.len == 2
assert caseDeq[0].kind == kA and caseDeq[0].a == 10
assert caseDeq[1].kind == kB and caseDeq[1].b == 20

# 2. Dead slots preceding live elements in `Deque[Color]` (`addFirst`).
func makeColorDeque(): Deque[Color] =
  result = initDeque[Color](4)
  result.addFirst(Green)
  result.addFirst(Blue)

const colorDeq = makeColorDeque()
assert colorDeq.len == 2
assert colorDeq[0] == Blue
assert colorDeq[1] == Green

# 3. Array with out-of-range non-zero enum value via `exprexec`.
func makeColorArr(): array[3, Color] =
  [cast[Color](0), Green, Blue]

const colorArr = makeColorArr()
assert ord(colorArr[0]) == 0
assert colorArr[1] == Green
assert colorArr[2] == Blue

# 4. Holey enum gap value in a tuple via `exprexec`.
func makeHoleyPair(): (Holey, int) =
  (cast[Holey](2), 42)

const holeyPair = makeHoleyPair()
assert ord(holeyPair[0]) == 2
assert holeyPair[1] == 42

# 5. Negative-based enum with out-of-range value via `exprexec`.
func makeNegArr(): array[2, Neg] =
  [cast[Neg](-3), nB]

const negArr = makeNegArr()
assert ord(negArr[0]) == -3
assert negArr[1] == nB

# 6. Range over a non-zero enum and distinct over a non-zero enum via `exprexec`.
func makeSubArr(): array[2, SubColor] =
  [cast[SubColor](0), Blue]

const subArr = makeSubArr()
assert ord(subArr[0]) == 0
assert subArr[1] == Blue

func makeDistArr(): array[2, DistColor] =
  [cast[DistColor](0), DistColor(Blue)]

const distArr = makeDistArr()
assert ord(Color(distArr[0])) == 0
assert ord(Color(distArr[1])) == 3

# 7. Direct in-process `expreval` folding of `cast[Enum]` and follow-up const ops.
const c0 = cast[Color](0)
const cMask = cast[Color](-1'i8)
const cValid = cast[Color](2)
const ordC0 = ord(c0)
const castBack = cast[uint8](c0)
const eqRed = (c0 == Red)
const eqSelf = (c0 == cast[Color](0))
const ltRed = (c0 < Red)
const cNeg = cast[Neg](-3)
const ordNeg = ord(cNeg)

assert ordC0 == 0 and castBack == 0'u8
assert not eqRed and eqSelf and ltRed
assert ord(cMask) == 255
assert cValid == Green
assert ord(cNeg) == -3 and ordNeg == -3
