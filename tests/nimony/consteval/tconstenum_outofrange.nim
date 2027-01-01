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
  DistSubColor = distinct SubColor
  DistPtr = distinct pointer

  OtherEnum = enum
    oeC
    oeD

  WideEnum = enum
    weA = 0
    weB = 0x80000000'u32

  WideEnumB = enum
    webA = 0
    webB = 0x80000000'u32

  WideEnumMixed = enum
    wemLo = -1
    wemHi = 0x80000000'u32

  HoleyZero = enum
    hzA = 0
    hzB = 2

  SmallNeg {.size: 1.} = enum
    snA = -2
    snB = -1

  SmallNegGap {.size: 1.} = enum
    sngA = -2
    sngB = 0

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

# 8. `distinct pointer` cast keeps pointer address truncation semantics.
const distPtrByte = int(cast[uint8](cast[DistPtr](259)))
assert distPtrByte == 3

# 9. Self-cast of high-bit unsigned enum member preserves its declared value.
const weCast = cast[WideEnum](weB)
const weSame = (weCast == weB)
assert weSame and ord(weCast) == ord(weB) and ord(weCast) == 0x80000000

# 10. Follow-up `cast[float32]` and `cast[pointer]` on `cast[Enum](raw)`.
const fFromEnum = cast[float32](cast[Color](0))
const pFromEnum = cast[pointer](cast[Color](3))
assert fFromEnum == 0.0'f32
assert cast[int](pFromEnum) == 3

# 11. Converting `cast[E](0)` to another enum where 0 is valid, and direct
#     `cast[distinct E](0)` matching `exprexec` results.
const convOther = OtherEnum(cast[Color](0))
assert convOther == oeC

func makeDistColor(): DistColor = cast[DistColor](0)
const distVia = makeDistColor()
const distDirect = cast[DistColor](0)
assert ord(Color(distVia)) == 0
assert ord(Color(distDirect)) == 0
assert ord(Color(distVia)) == ord(Color(distDirect))

# 12. Narrow signed-backed enum cast through `pointer` keeps operand bit width.
const ptrSmallDecl = cast[uint](cast[pointer](cast[SmallNeg](255'u8)))
const ptrSmallOor = cast[uint](cast[pointer](cast[SmallNegGap](255'u8)))
assert ptrSmallDecl == 255'u
assert ptrSmallOor == 255'u

# 13. `range[Red..Blue]` direct `cast`, top-level `exprexec`, `block:`, and `Deque`.
func makeSub(): SubColor = cast[SubColor](0)
const subSingle = makeSub()
const subBlock = block: [cast[SubColor](0), Blue]
const subDirectOor = cast[SubColor](0)
const subDirectOk = cast[SubColor](2)

func makeSubDeque(): Deque[SubColor] =
  result = initDeque[SubColor](4)
  result.addFirst(Green)
  result.addFirst(Blue)
const subDeq = makeSubDeque()

assert ord(subSingle) == 0
assert ord(subBlock[0]) == 0 and subBlock[1] == Blue
assert ord(subDirectOor) == 0
assert subDirectOk == Green
assert subDeq.len == 2 and subDeq[0] == Blue and subDeq[1] == Green

# 14. Unreachable checked enum conversion stays allowed in runtime and `block:`.
proc runtimeUnreachable(): Color =
  if false: Color(0) else: Red
const ctUnreachable = block:
  if false: Color(0) else: Red
const ctValidVar = block:
  var k = 2
  Color(k)
func makeValidColor(n: int): Color = Color(n)
const ctValidFunc = makeValidColor(3)
assert runtimeUnreachable() == Red
assert ctUnreachable == Red
assert ctValidVar == Green
assert ctValidFunc == Blue

# 15. Holey enum sets via `exprexec` (`unravelSet` must not reject gaps).
const holeySet = block: {hzA, hzB}
assert hzA in holeySet and hzB in holeySet

# 16. Cross-enum conversion of high-bit unsigned enum member in `exprexec`.
func makeWideB(x: WideEnum): WideEnumB = WideEnumB(x)
const wideBVal = makeWideB(weB)
assert ord(wideBVal) == 0x80000000 and wideBVal == webB

# 17. Nested `const`, `when`, and `static` enum conversions inside `exprexec` procs.
func twoVal(): int = 2
func staticColorOrd[X: static[Color]](): int = ord(X)
func nestedConstColor(): Color =
  const c1 = Color(sizeof(uint16))
  const c2 = Color(twoVal())
  let k = staticColorOrd[c1]()
  when Color(sizeof(uint16)) == Green:
    assert c1 == Green and c2 == Green and k == 2
    c1
  else:
    Red
const ctNestedColor = nestedConstColor()
assert nestedConstColor() == Green and ctNestedColor == Green

# 18. Widening `SubColor` to `Color` agrees across named, direct, and `block:`.
const subToColorNamed = Color(subDirectOor)
const subToColorDirect = Color(cast[SubColor](0))
const subToColorBlock = block: Color(cast[SubColor](0))
assert ord(subToColorNamed) == 0
assert ord(subToColorDirect) == 0
assert ord(subToColorBlock) == 0

# 19. `distinct range[Red..Blue]` across direct `cast`, `exprexec`, array, and `Deque`.
const distSubDirect = cast[DistSubColor](0)
func makeDistSub(): DistSubColor = cast[DistSubColor](0)
const distSubVia = makeDistSub()
func makeDistSubArr(): array[2, DistSubColor] = [cast[DistSubColor](0), DistSubColor(Blue)]
const distSubArr = makeDistSubArr()
func makeDistSubDeq(): Deque[DistSubColor] =
  result = initDeque[DistSubColor](4)
  result.addFirst(DistSubColor(Green))
  result.addFirst(DistSubColor(Blue))
const distSubDeq = makeDistSubDeq()
assert ord(SubColor(distSubDirect)) == 0
assert ord(SubColor(distSubVia)) == 0
assert ord(SubColor(distSubArr[0])) == 0 and SubColor(distSubArr[1]) == Blue
assert distSubDeq.len == 2 and SubColor(distSubDeq[0]) == Blue and SubColor(distSubDeq[1]) == Green

# 20. Mixed signed/high-bit enum cross-conversion via `exprexec`.
func makeWideFromMixed(v: WideEnumMixed): WideEnumB = WideEnumB(v)
const wideMixedVal = makeWideFromMixed(wemHi)
assert ord(wideMixedVal) == 0x80000000 and wideMixedVal == webB

# 21. Unwrapping `distinct range[...]` inline, named, and inside `block:`.
const distSubUnwrapInline = ord(SubColor(cast[DistSubColor](0)))
const distSubUnwrapNamed = ord(SubColor(distSubDirect))
const distSubUnwrapBlock = block: ord(SubColor(cast[DistSubColor](0)))
assert distSubUnwrapInline == 0
assert distSubUnwrapNamed == 0
assert distSubUnwrapBlock == 0

# 22. Integer range cast vs in-range conversion inside `block:`.
type IntRange3 = range[1..3]
const intRangeOk = int(block: IntRange3(cast[int](3'u64)))
const intRangeCast = int(block: cast[IntRange3](4'u64))
assert intRangeOk == 3 and intRangeCast == 4
