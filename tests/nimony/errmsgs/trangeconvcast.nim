# An inner `cast[int]` must not exempt an enclosing checked `range[lo..hi]`
# conversion from `contracts_fir.checkRangeAssign`.

type R = range[1..3]
let x = R(cast[int](4'u64))
