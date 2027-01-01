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

  BadPtrEnum = enum
    bpeA = cast[pointer](1)

const zeroConst = 0
const ptrConst = cast[pointer](1)
proc code[X: static[ZeroBased]](): int = ord(X)
func makeColor(n: int): Color = Color(n)
func zeroVal(): int = 0

const badPtrCmp = cast[pointer](-1) == cast[pointer](high(uint))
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
let badStaticPtr = code[ptrConst]()
let badStaticPtrDirect = code[cast[pointer](1)]()
