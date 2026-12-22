# A custom pragma attachment is not a bare {.pragma.} marker.
template first() {.pragma.}
template regular() {.first.} = discard
type T* {.regular.} = object
