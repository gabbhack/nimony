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

proc isNameChecked*(c: var CheckedPragmas; name: StrId; sym: SymId): bool =
  ## A raw annotation (e.g. from `push`) must share the key of its preserved
  ## form. Only fall back to the spelling when there is no template symbol.
  if sym != NoSymId:
    result = c.custom.containsOrIncl(sym)
  else:
    result = name != StrId(0) and c.idents.containsOrIncl(name)

proc isPragmaChecked*(c: var CheckedPragmas; pk: NimonyPragma; n: Cursor; kind: SymKind;
                      wrapped: bool): bool =
  ## `n` is the unwrapped pragma head. Use the same key whether `pk` came
  ## from the canonical spelling or an `ignoreStyle` lookup.
  if pk == CallConvP:
    # `callConv: X` shares a slot with a directly specified calling convention.
    result = not kind.isRoutine or c.callconv != NoCallConv
    # Only a bounded `kv` or `call` can have an argument after the head.
    # The next token after a bare `callConv` is another pragma.
    if not result and wrapped:
      var arg = n
      inc arg
      if arg.isIdent:
        c.callconv = callConvKind(arg)
  elif pk == PragmaP and (let sym = preservedPragmaSym(n); sym != NoSymId):
    result = c.custom.containsOrIncl(sym)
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
    let wrapped = n.substructureKind == KvU or n.exprKind == CallX
    let head = if wrapped: n.sub else: n
    if (let pk = pragmaKind(head); pk != NoPragma):
      result = c.isPragmaChecked(pk, head, kind, wrapped)
    elif kind.isRoutine and (let cc = callConvKind(head); cc != NoCallConv):
      result = c.callconv != NoCallConv
      if not result:
        c.callconv = cc
