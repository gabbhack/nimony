# Out-of-range checked enum conversions and non-enum pointer casts must be
# rejected at compile time (both directly and inside `block:` expressions).

type
  Color = enum
    Red = 1
    Green = 2
    Blue = 3

  Kind = enum
    kA = 1
    kB = 2

  BadPtrEnum = enum
    bpeA = cast[pointer](1)

const zeroConst = 0
const badPtrCmp = cast[pointer](-1) == cast[pointer](high(uint))
const badDirect = Color(0)
const badBlock = block: Color(0)
const badConstArg = block: Color(zeroConst)
const badOtherEnum = Kind(cast[Color](0))
