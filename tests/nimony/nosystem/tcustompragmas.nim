# Rechecking a type must preserve distinct custom pragmas in source order.
type int {.magic: Int.}

template first() {.pragma.}
template second() {.pragma.}

type
  A* {.first, second.} = object
    x* {.first, second.}: int

  B* {.second, first.} = object
    x* {.second, first.}: int

  C* {.first, packed, first, second, packed.} = object
