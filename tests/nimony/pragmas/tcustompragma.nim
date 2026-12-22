{.pragma: customPragma, noinit, discardable, tags: [].}

func foo(): int {.customPragma.} = discard

foo()

# A user pragma on a module-level type: those are checked in the first sem
# phase, which must have seen the `{.pragma.}` line.
{.pragma: tp, bycopy.}

type O {.tp.} = object
  a: int

discard O(a: 1)

# A user pragma naming a pragma only an object type takes.
import std/assertions
{.pragma: tq, packed.}

type P {.tq.} = object
  a: int8
  b: int32

assert sizeof(P) == 5

# An annotation on a regular template must not turn it into a pragma declaration.
template first() {.pragma.}
var ran = false
template wrap(body: untyped) {.first.} =
  body
  ran = true

proc wrapped() {.wrap.} = discard
wrapped()
assert ran
