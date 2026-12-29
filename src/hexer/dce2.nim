#
#
#           Hexer Compiler
#        (c) Copyright 2025 Andreas Rumpf
#
#    See the file "license.txt", included in this
#    distribution, for details about the copyright.
#

## Dead code elimination and generic instance merging.

import std / [os, tables, hashes, sets, assertions, syncio, algorithm]
include ".." / lib / nifprelude
include ".." / lib / compat2

import ".." / lib / [symparser, lengiface]
import dce1
import ".." / lengc / [leng_model]

type
  ResolveTable = Table[string, SymId]
    # `foo.1.I<type hash>` -> `foo.1.I<type hash>.module`
    # that is selected for the generic instance

  InstKey = object
    name: StrId
    disamb: int32
    dedup: StrId

  InstResolveTable = Table[InstKey, SymId]

  RewriteCtx = object
    resolved: ResolveTable
    cache: Table[SymId, SymId]

func hash(k: InstKey): Hash {.inline.} =
  var h: Hash = 0
  h = h !& hash(k.name)
  h = h !& hash(k.disamb)
  h = h !& hash(k.dedup)
  result = !$h

proc instKey(sym: SymId): InstKey {.inline.} =
  let s = pool.sym(sym)
  result = InstKey(name: s.name, disamb: s.disamb, dedup: s.dedup)

proc resolveSymbolConflicts(modules: openArray[ModuleAnalysis]): InstResolveTable =
  # Resolve conflicts between duplicate symbols (e.g., generic instantiations)
  # Returns: symbol mapping from key to canonical
  result = initTable[InstKey, SymId]()
  for i in 0 ..< modules.len:
    for offer in modules[i].offers:
      let key = instKey(offer)
      let existing = result.getOrDefault(key, SymId(0))
      # deterministic pick among the copies: the smallest spelling wins
      if existing == SymId(0) or pool.symString(offer) < pool.symString(existing):
        result[key] = offer

proc translateInst(resolved: InstResolveTable; sym: SymId): SymId {.inline.} =
  if pool.symIsInstantiation(sym):
    result = resolved.getOrDefault(instKey(sym), sym)
  else:
    result = sym

proc translateCached(rc: var RewriteCtx; sym: SymId): SymId {.inline.} =
  if pool.symIsLocal(sym) or not pool.symIsInstantiation(sym):
    return sym
  result = rc.cache.getOrDefault(sym, SymId(0))
  if result == SymId(0):
    result = rc.resolved.getOrDefault(pool.symWithoutModule(sym), sym)
    rc.cache[sym] = result

proc markLive(moduleGraphs: openArray[ModuleAnalysis];
              modIdToIdx: Table[StrId, int];
              resolved: InstResolveTable): seq[HashSet[SymId]] =
  var worklist = newSeq[SymId](0)
  result = newSeq[HashSet[SymId]](moduleGraphs.len)

  for i in 0 ..< moduleGraphs.len:
    result[i] = initHashSet[SymId]()
    for root in moduleGraphs[i].roots:
      worklist.add(root)

  while worklist.len > 0:
    let sym = translateInst(resolved, worklist.pop())
    let modId = pool.sym(sym).module
    assert modId != StrId(0), "moduleName is empty for " & pool.symString(sym)
    let idx = modIdToIdx.getOrDefault(modId, -1)
    assert idx >= 0, "moduleName is not in result for " & pool.symString(sym)

    # Check if symbol is already live in its owning module
    if not result[idx].containsOrIncl(sym):
      let sl = moduleGraphs[idx].usesRange.getOrDefault(sym)
      if sl.count > 0:
        let first = int(sl.first)
        let stop = first + int(sl.count)
        for j in first ..< stop:
          let dep = moduleGraphs[idx].useDeps[j]
          let s = translateInst(resolved, dep)
          let smodId = pool.sym(s).module
          if smodId != StrId(0):
            let sidx = modIdToIdx.getOrDefault(smodId, -1)
            assert sidx >= 0, "sowner is not in result for " & pool.symString(s)
            if s notin result[sidx]:
              worklist.add(s)

template toLengName(sym: SymId): SymId = sym

proc trNoResolved(dest: var TokenBuf; n: var Cursor; alive: HashSet[SymId]) =
  ## Fast path when this module has no instantiation remappings (`resolved.len == 0`):
  ## live declarations and types copy in bulk via `takeTree`.
  case n.kind
  of TagLit:
    case n.stmtKind
    of TypeS:
      dest.takeTree n
    of ProcS, VarS, ConstS, GvarS, TvarS:
      let head = n.childCursor
      if head.isSymbolDef:
        let def = head.symId
        if pool.symIsLocal(def) or alive.contains(def):
          dest.takeTree n
        else:
          skip n
      else:
        dest.takeTree n
    else:
      dest.addParLe(n.cursorTagId, n.info)
      n.into:
        while n.hasMore:
          trNoResolved dest, n, alive
      dest.addParRi()
  else:
    dest.takeTree n

proc tr(dest: var TokenBuf; n: var Cursor; alive: HashSet[SymId]; rc: var RewriteCtx) =
  case n.kind
  of TagLit:
    let stmtKind = n.stmtKind
    case stmtKind
    of TypeS:
      # types are fundamentally different from procs when it comes to generic instantiations:
      # We need to ensure **consistency** for types, but for procs we need to ensure **uniqueness**.
      let headTag = n.cursorTagId
      dest.addParLe(headTag, n.info)
      n.into:
        if n.isSymbolDef:
          let def = n.symId
          let t = translateCached(rc, def)
          dest.addSymDef t.toLengName, n.info
          skip n # skip symbol def (atom)
          while n.hasMore:
            tr dest, n, alive, rc
        else:
          # let errors propagate:
          while n.hasMore:
            tr dest, n, alive, rc
      dest.addParRi()

    of ProcS, VarS, ConstS, GvarS, TvarS:
      let headTag = n.cursorTagId
      let headInfo = n.info
      n.into:
        if n.isSymbolDef:
          let def = n.symId
          if pool.symIsLocal(def):
            dest.addParLe(headTag, headInfo)
            dest.addSymDef def.toLengName, n.info
            inc n # skip symbol def
            while n.hasMore:
              tr dest, n, alive, rc
            dest.addParRi()
          elif alive.contains(def):
            let t = translateCached(rc, def)
            if t != def:
              # we are a loser and need to add an `extern` declaration:
              dest.addParLe(globalTags.registerTag("imp"), headInfo)

              dest.addParLe(headTag, headInfo)
              dest.addSymDef t.toLengName, n.info
              inc n # skip symbol def
              var untilBody = if stmtKind == ProcS: 3 else: 2 # pragmas type (for procs: return type)
              while n.hasMore and untilBody > 0:
                dec untilBody
                tr dest, n, alive, rc
              skip n # skip the body
              # replace it with an empty body:
              dest.addDotToken()
              dest.addParRi()
              dest.addParRi() # also close the "imp" declaration
            else:
              dest.addParLe(headTag, headInfo)
              dest.addSymDef def.toLengName, n.info
              inc n # skip symbol def
              while n.hasMore:
                tr dest, n, alive, rc
              dest.addParRi()
          else:
            # skip it, it's dead
            inc n # skip symbol def
            while n.hasMore: skip n
        else:
          # let errors propagate:
          dest.addParLe(headTag, headInfo)
          while n.hasMore:
            tr dest, n, alive, rc
          dest.addParRi()
    else:
      dest.addParLe(n.cursorTagId, n.info)
      n.into:
        while n.hasMore:
          tr dest, n, alive, rc
      dest.addParRi()
  of Symbol:
    let t = translateCached(rc, n.symId)
    dest.addSymUse t.toLengName, n.info
    inc n
  of SymbolDef:
    let t = translateCached(rc, n.symId)
    dest.addSymDef t.toLengName, n.info
    inc n
  else: # atoms and suffix kinds; classic: a physical ParRi cannot appear here
    dest.takeTree n

proc rewriteModule(file: string; live: HashSet[SymId]; resolved: ResolveTable; outdir: string) =
  var buf = parseFromFile(file)
  var n = beginRead(buf)
  var dest = createTokenBuf(buf.len)
  # `(stmts` is opened here rather than by `tr` so the leading `(dce …)` can be
  # dropped: it is hexer's analysis section for `dceLive`, not code, and the
  # back end must never see it. Only the head statement can be one, so this
  # costs the emit a single comparison.
  dest.addParLe n.cursorTagId, n.info
  n.into:
    if n.isTagLit and n.cursorTagId == globalTags.registerTag(dceName):
      skip n
    if resolved.len == 0:
      while n.hasMore:
        trNoResolved dest, n, live
    else:
      var rc = RewriteCtx(resolved: resolved, cache: initTable[SymId, SymId]())
      while n.hasMore:
        tr dest, n, live, rc
  dest.addParRi()
  let outPath =
    if outdir.len > 0:
      outdir / splitModulePath(file).name & ".c.nif"
    else:
      file.changeModuleExt ".c.nif"
  try:
    writeFile(dest, outPath)
    writeLengInterface(dest, outPath)
  except:
    quit "could not write file: " & outPath

proc deadCodeElimination*(files: openArray[string]; outdir: string) =
  ## Single-shot DCE: read every module's analysis section, compute global
  ## liveness, then sequentially rewrite each module's .x.nif to .c.nif. Kept
  ## for the single-process API; the build pipeline now goes through the split
  ## `computeLiveSet` + `dceEmit` pair so the per-module rewrite step
  ## parallelizes across modules.
  var graphs = newSeq[ModuleAnalysis](files.len)
  var modIdToIdx = initTable[StrId, int](files.len * 2)
  for i, file in files:
    let modName = splitModulePath(file).name
    modIdToIdx[pool.strings.getOrIncl(modName)] = i
    graphs[i] = readModuleAnalysis(file)

  let instResolved = resolveSymbolConflicts(graphs)
  let live = markLive(graphs, modIdToIdx, instResolved)
  var resolved = initTable[string, SymId](instResolved.len * 2)
  for winner in instResolved.values:
    resolved[pool.symWithoutModule(winner)] = winner
  for i, file in files:
    rewriteModule(file, live[i], resolved, outdir)

# ---- Split DCE: liveness computation and per-module emit -----------------

const
  liveTag    = "live"      # `(live (sym Symbol Symbol …))` — per-module live syms
  resolveTag = "resolved"  # `(resolved (kv String Symbol)*)` — generic-instance picks
  modTag     = "mod"       # `(mod String (sym …)*)` — block per module
  symTag     = "sym"

proc writeLiveFile*(outfile: string; resolved: ResolveTable;
                    modName: string; live: HashSet[SymId]) =
  ## Serialize one module's slice of the global DCE result to the file its
  ## `dceEmit` reads. Symbols are written with their full module suffix (no
  ## abbreviation): the dotted-suffix shortcut expands using the reader's
  ## `thisModule`, which is derived from the filename, but the resolve entries
  ## name winners from other modules, where that expansion would be wrong. So
  ## we pay the file-size cost rather than mis-expand.
  ##
  ## In name order, for the reason `dce1.sortedSymNames` gives.
  ##
  ## Written only when it changed: it is the module's interface to its
  ## `dceEmit`, and a program-wide liveness pass that leaves this module's
  ## share alone must not re-run that module's emit and everything after it.
  var b = nifbuilder.open(outfile, writeMode = OnlyIfChanged)
  b.withTree "stmts":
    b.withTree resolveTag:
      for key in sortedKeys(resolved):
        b.withTree "kv":
          b.addStrLit key
          let winner = resolved.getOrQuit(key)
          b.addSymbol pool.symString(winner), ""
    b.withTree liveTag:
      b.withTree modTag:
        b.addStrLit modName
        for s in sortedSymNames(live):
          b.addSymbol s, ""
  b.close()

type
  SummaryEntry = tuple[name: string, count: int]

proc cmpSummaryEntry(a, b: SummaryEntry): int =
  cmp(a.name, b.name)

proc writeSummaryFile(outfile: string; modNames: openArray[string];
                      live: openArray[HashSet[SymId]]) =
  ## The program's DCE result in numbers: how many symbols of each module
  ## survived. Unlike the `.live.nif` files, which are each module's interface
  ## to its `dceEmit` and written only on change, this is written on every
  ## run: it is what tells the build that `dceLive` is done with its inputs.
  var order = newSeq[SummaryEntry](modNames.len)
  for i in 0 ..< modNames.len:
    order[i] = (modNames[i], live[i].len)
  sort order, cmpSummaryEntry
  var b = nifbuilder.open(outfile)
  b.withTree "stmts":
    for entry in order:
      b.withTree modTag:
        b.addStrLit entry.name
        b.addIntLit entry.count
  b.close()

type
  LiveSet* = object
    resolved*: ResolveTable
    live*: Table[string, HashSet[SymId]]

proc readLiveFile*(infile: string): LiveSet =
  var buf = parseFromFile(infile)
  var n = beginRead(buf)
  result = LiveSet(
    resolved: initTable[string, SymId](),
    live: initTable[string, HashSet[SymId]]())
  if n.stmtKind != StmtsS:
    raiseAssert infile & ": expected (stmts ...)"
  let liveTagId = globalTags.registerTag(liveTag)
  let resolveTagId = globalTags.registerTag(resolveTag)
  let modTagId = globalTags.registerTag(modTag)
  n.into:                                       # (stmts ...)
    while n.hasMore:
      if not n.isTagLit:
        raiseAssert infile & ": expected ParLe"
      if n.cursorTagId == resolveTagId:
        n.into:                                 # (resolved ...)
          while n.hasMore:
            if n.isTagLit and n.substructureKind == KvU:
              n.into:                           # (kv ...)
                if not n.isStringLit:
                  raiseAssert infile & ": kv key must be StringLit"
                let key = pool.strings[n.strId]
                skip n
                if n.kind != Symbol:
                  raiseAssert infile & ": kv value must be Symbol"
                result.resolved[key] = n.symId
                skip n
                if n.hasMore:
                  raiseAssert infile & ": expected ')' closing kv"
            else:
              raiseAssert infile & ": expected (kv …)"
      elif n.cursorTagId == liveTagId:
        n.into:                                 # (live ...)
          while n.hasMore:
            if not n.isTagLit or n.cursorTagId != modTagId:
              raiseAssert infile & ": expected (mod …)"
            n.into:                             # (mod ...)
              if not n.isStringLit:
                raiseAssert infile & ": (mod) name must be StringLit"
              let modName = pool.strings[n.strId]
              skip n
              var syms = initHashSet[SymId]()
              while n.hasMore:
                if n.kind != Symbol:
                  raiseAssert infile & ": expected Symbol in (mod)"
                syms.incl n.symId
                skip n
              result.live[modName] = syms
      else:
        raiseAssert infile & ": expected (resolved|live …)"

type
  WinnerEntry = tuple[key, sym: string]

proc cmpWinnerEntry(a, b: WinnerEntry): int =
  cmpNames(a.key, b.key)

proc writeLiveFileEntries(outfile: string; entries: openArray[WinnerEntry];
                          modName: string; live: HashSet[SymId]) =
  var b = nifbuilder.open(outfile, writeMode = OnlyIfChanged)
  b.withTree "stmts":
    b.withTree resolveTag:
      for e in entries:
        b.withTree "kv":
          b.addStrLit e.key
          b.addSymbol e.sym, ""
    b.withTree liveTag:
      b.withTree modTag:
        b.addStrLit modName
        for s in sortedSymNames(live):
          b.addSymbol s, ""
  b.close()

proc collectModuleWinners(a: ModuleAnalysis; resolved: InstResolveTable;
                          winners: var HashSet[SymId]) =
  ## The winners of `resolved` this module's emit can look up. `translate` maps
  ## only instantiations, and `dce1` records each one in this module's tree: a
  ## use as a root or in `uses`, a declaration's head as an offer.
  winners.clear()
  template checkSym(s: SymId) =
    if pool.symIsInstantiation(s):
      let w = resolved.getOrDefault(instKey(s), SymId(0))
      if w != SymId(0): winners.incl w
  for s in a.roots: checkSym s
  for s in a.offers: checkSym s
  for owner in a.usesRange.keys: checkSym owner
  for d in a.useDeps: checkSym d

proc computeLiveSet*(xnifFiles: openArray[string]; outdir: string) =
  ## Read every module's `(dce …)` section out of its `.x.nif`, compute the
  ## global resolve table + live sets, and write each module's share to
  ## `<M>.live.nif`: in `outdir`, or next to its `.x.nif` when that is "",
  ## as `rewriteModule` places a `.c.nif`. This is the small serial step in
  ## the split DCE pipeline — small because `readModuleAnalysis` parses one
  ## subtree per module and leaves the bodies on disk.
  var graphs = newSeq[ModuleAnalysis](xnifFiles.len)
  var modNames = newSeq[string](xnifFiles.len)
  var modIdToIdx = initTable[StrId, int](xnifFiles.len * 2)
  for i, file in xnifFiles:
    let modName = splitModulePath(file).name
    modNames[i] = modName
    modIdToIdx[pool.strings.getOrIncl(modName)] = i
    graphs[i] = readModuleAnalysis(file)

  let resolved = resolveSymbolConflicts(graphs)
  let live = markLive(graphs, modIdToIdx, resolved)
  var winnerCache = initTable[SymId, WinnerEntry]()
  var modWinners = initHashSet[SymId]()
  var entries = newSeq[WinnerEntry](0)
  for i, file in xnifFiles:
    let modName = modNames[i]
    let outfile =
      if outdir.len > 0: outdir / modName & ".live.nif"
      else: file.changeModuleExt ".live.nif"
    collectModuleWinners(graphs[i], resolved, modWinners)
    entries.setLen 0
    for w in modWinners:
      if not winnerCache.hasKey(w):
        winnerCache[w] = (pool.symWithoutModule(w), pool.symString(w))
      entries.add winnerCache.getOrQuit(w)
    sort entries, cmpWinnerEntry
    writeLiveFileEntries(outfile, entries, modName, live[i])
  if xnifFiles.len > 0:
    let mainFile = xnifFiles[0]
    let summary =
      if outdir.len > 0: outdir / splitModulePath(mainFile).name & ".dce.nif"
      else: mainFile.changeModuleExt ".dce.nif"
    writeSummaryFile(summary, modNames, live)

proc dceEmit*(xnif, liveFile, outdir: string) =
  ## Per-module emit: read `M.x.nif` plus its own `liveFile`, write
  ## `M.c.nif`. Multiple invocations run in parallel under the build
  ## scheduler.
  let ls = readLiveFile(liveFile)
  let modName = splitModulePath(xnif).name
  let liveForMod =
    if ls.live.hasKey(modName): ls.live.getOrQuit(modName)
    else: initHashSet[SymId]()
  rewriteModule(xnif, liveForMod, ls.resolved, outdir)
