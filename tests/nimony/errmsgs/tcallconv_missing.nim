# A missing or invalid argument must not consume the next pragma or cause a type mismatch.
{.feature: "ignoreStyle".}
proc bare() {.callConv, cdecl.} = discard
proc empty() {.callConv(), cdecl.} = discard
proc styled() {.Call_Conv, cdecl.} = discard
proc styledEmpty() {.Call_Conv(), cdecl.} = discard
proc number() {.callConv: 123, cdecl.} = discard
proc literal() {.Call_Conv: "cdecl", cdecl.} = discard

let a*: proc() {.cdecl.} = bare
let b*: proc() {.cdecl.} = empty
let c*: proc() {.cdecl.} = styled
let d*: proc() {.cdecl.} = styledEmpty
let e*: proc() {.cdecl.} = number
let f*: proc() {.cdecl.} = literal
