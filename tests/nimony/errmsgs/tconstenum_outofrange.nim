# Out-of-range checked enum conversions and non-enum pointer casts must be
# rejected at compile time (both directly and inside `exprexec` expressions).

type
  Color = enum
    Red = 1
    Green = 2
    Blue = 3

  ZeroBased = enum
    zA
    zB

  Kind = enum
    kA = 1
    kB = 2

  Holey = enum
    hA = 1
    hB = 4
    hC = 9

  SubHoley = range[hA..hC]

  BadPtrEnum = enum
    bpeA = cast[pointer](1)

const zeroConst = 0
const ptrConst = cast[pointer](1)
const enumConst = cast[Color](4)
proc code[X: static[ZeroBased]](): int = ord(X)
proc ptrCode[X: static[pointer]](): int = cast[int](X)
proc typedPtrCode[X: static[ptr int]](): int = cast[int](X)
func makeColor(n: int): Color = Color(n)
func zeroVal(): int = 0

const badDirect = Color(0)
const badSizeDirect = Color(sizeof(uint32))
const badCallDirect = Color(zeroVal())
const badBlock = block: Color(0)
const badConstArg = block: Color(zeroConst)
const badSizeBlock = block: Color(sizeof(uint32))
const badCallBlock = block: Color(zeroVal())
const badFunc = makeColor(0)
const badVar = block:
  var k = 0
  Color(k)
const badFloat = block: Color(0.0)
const badTrunc = block: Color(257)
const badOtherEnum = Kind(cast[Color](0))
const badSubHoleyDirect = ord(SubHoley(2))
const badSubHoleyBlock = block: SubHoley(2)
const badSubHoleyCastDirect = SubHoley(cast[Holey](2))
const badSubHoleyCastBlock = block: SubHoley(cast[Holey](2))
const badSubHoleyGuarded = block:
  var h = cast[Holey](2)
  if h >= hA and h <= hC: SubHoley(h) else: SubHoley(hA)
# The result of the conversion need not reach the serializer.
func asOrdinal(n: int): int = ord(Color(n))
const badOrdinal = asOrdinal(257)

let badStaticPtr = code[ptrConst]()
let badStaticPtrDirect = code[cast[pointer](1)]()
let badStaticEnumAsPtr = ptrCode[enumConst]()
let badStaticEnumAsTypedPtr = typedPtrCode[enumConst]()

# This body lives in the shared toolchain cache. Its checked conversion
# BranchCond(ord(c) xor 1) must reject 3 even when the import is already built.
import ../../../src/nifasm/rv32/encoder
const goodImport = invert(Beq)
const badImport = invert(cast[BranchCond](2))

# A declared high ordinal occupies the same bits as a negative int32.
type
  Wide = enum zero, highBit = 0x80000000'u32
  Negative {.size: 8.} = enum first = -2147483648, last = -1
func convert(x: Wide): Negative = Negative(x)
func fromUnsigned(x: uint): Negative = Negative(x)
const badSign = convert(highBit)
const badUnsigned = fromUnsigned(high(uint))
