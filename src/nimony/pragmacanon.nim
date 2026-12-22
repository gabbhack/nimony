import std / [sets]
include ".." / lib / nifprelude
import nimony_model, decls, identstyle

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

proc builtinPragmaKind*(head: Cursor; ignoreStyle: bool): NimonyPragma =
  result = pragmaKind(head)
  if result == NoPragma and ignoreStyle and head.isIdent:
    result = pragmaKindByStyle(head.strId)

proc isChecked*(c: var CheckedPragmas; n: Cursor; kind: SymKind; ignoreStyle = false): bool =
  ## Reject inapplicable pushed pragmas before opening the declaration's
  ## pragma list: an empty list and a dot give different generic type keys.
  let wrapped = n.substructureKind == KvU or n.exprKind == CallX
  let head = if wrapped: n.sub else: n
  let pk = builtinPragmaKind(head, ignoreStyle)
  if pk == NoPragma:
    # Raw custom pragmas are checked by `semPragma` after name resolution.
    if not kind.isRoutine:
      result = callConvKind(n) != NoCallConv
    elif (let cc = callConvKind(head); cc != NoCallConv):
      result = c.callconv != NoCallConv
      if not result:
        c.callconv = cc
    else:
      result = false
  elif pk == CallConvP:
    # `callConv: X` shares a slot with a directly specified calling convention.
    result = not kind.isRoutine or c.callconv != NoCallConv
    # Only a bounded `kv` or `call` can have an argument after the head.
    # The next token after a bare `callConv` is another pragma.
    if not result and wrapped:
      var arg = head
      inc arg
      if arg.isIdent:
        c.callconv = callConvKind(arg)
  elif pk == PragmaP and (let sym = preservedPragmaSym(head); sym != NoSymId):
    result = c.custom.containsOrIncl(sym)
  else:
    result = pk in c.pragmas
    if not result:
      c.pragmas.incl pk
