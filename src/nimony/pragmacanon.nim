import std / [sets]
include ".." / lib / nifprelude
import nimony_model, decls

type
  CheckedPragmas* = object
    pragmas: set[NimonyPragma]
    callconv: CallConv = NoCallConv
    idents: HashSet[StrId]  # raw names without a template symbol
    custom: HashSet[SymId]  # resolved custom pragma templates

proc preservedPragmaSym*(n: Cursor): SymId =
  ## An attachment `(pragma <sym> ...)` names its template, unlike the bare
  ## `(pragma)` marker that declares a custom pragma.
  if n.isTagLit and n.pragmaKind == PragmaP:
    let arg = n.sub
    if arg.isSymbol:
      return arg.symId
  result = NoSymId

proc isCustomChecked*(c: var CheckedPragmas; sym: SymId): bool =
  result = c.custom.containsOrIncl(sym)

proc isNameChecked*(c: var CheckedPragmas; name: StrId; sym: SymId): bool =
  ## A raw annotation (e.g. from `push`) must share the key of its preserved
  ## form. Only fall back to the spelling when there is no template symbol.
  if sym != NoSymId:
    result = c.isCustomChecked(sym)
  else:
    result = name != StrId(0) and c.idents.containsOrIncl(name)

proc isPragmaChecked*(c: var CheckedPragmas; pk: NimonyPragma; n: Cursor; kind: SymKind): bool =
  ## `n` is the unwrapped pragma head. Use the same key whether `pk` came
  ## from the canonical spelling or an `ignoreStyle` lookup.
  if pk == CallConvP:
    # `callConv: X` shares a slot with a directly specified calling convention.
    result = not kind.isRoutine or c.callconv != NoCallConv
    if not result:
      var arg = n
      inc arg
      c.callconv = callConvKind(arg)
  elif pk == PragmaP and (let sym = preservedPragmaSym(n); sym != NoSymId):
    result = c.isCustomChecked(sym)
  else:
    result = pk in c.pragmas
    if not result:
      c.pragmas.incl pk

proc isChecked*(c: var CheckedPragmas; n: Cursor; kind: SymKind): bool =
  ## Raw custom pragmas are checked by `semPragma` after name resolution.
  result = false
  if not kind.isRoutine and callConvKind(n) != NoCallConv:
    result = true
  else:
    var n2 = n
    if n2.substructureKind == KvU or n2.exprKind == CallX:
      inc n2
    if (let pk = pragmaKind(n2); pk != NoPragma):
      result = c.isPragmaChecked(pk, n2, kind)
    elif kind.isRoutine and (let cc = callConvKind(n2); cc != NoCallConv):
      result = c.callconv != NoCallConv
      if not result:
        c.callconv = cc
