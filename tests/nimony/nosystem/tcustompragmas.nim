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

template meta*() {.first, pragma.} # An attachment must not hide the marker.
type Marked* {.meta.} = object

# The duplicate is introduced by expanding an alias, not by repeating a name.
{.pragma: both, first, second.}
proc aliased*() {.first, both.} = discard

{.push second.}
type
  PushedType* = object
  MixedType* {.first.} = object

proc pushedProc*() = discard
proc mixedProc*() {.first.} = discard
{.pop.}

type untyped {.magic: Expr.}
template tagged(x: untyped) {.pragma.}

# The explicit argument wins over the pushed default on every pass.
{.push tagged: 0.}
type
  Annotated* {.first, tagged: 42, second.} = object
  Defaulted* = object
{.pop.}

# On single-pass fields the spelling and alias order must not matter.
{.feature: "ignoreStyle".}
{.pragma: myCursor, cursor.}
type Styled* = object
  x* {.first, cursor, second, Cursor.}: int
  y* {.Cursor, CURSOR.}: int
  z* {.Cursor, cursor.}: int
  a* {.cursor, myCursor.}: int
  b* {.myCursor, cursor.}: int

{.push Packed.}
type
  PushedPacked* = object
  ExplicitPacked* {.packed.} = object
{.pop.}

proc explicitConvention*() {.Call_Conv: cdecl, noconv.} = discard
proc calledConvention*() {.Call_Conv(cdecl), noconv.} = discard
{.push Call_Conv: cdecl.}
type PushedCallback* = proc(x: int)
proc pushedConvention*(x: int) = discard
proc withConvention*() {.noconv.} = discard
{.pop.}
