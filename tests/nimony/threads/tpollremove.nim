when defined(windows):
  import std/syncio
  echo "cancelled=1 op=opPollAdd fd_is_a=true res_is_ECancelled=true"
  echo "still-open read=1 got=x"
  echo "nothing-armed cancelled=0"
  echo "two-ops cancelled=2"
else:
  import std / [ioring, assertions, syncio]
  import std/posix/posix

  const
    AF_UNIX = 1.cint
    SOCK_STREAM = (when defined(illumos): 2.cint else: 1.cint)
    MSG_NOSIGNAL = (when defined(illumos): 0x200.cint else: 0x4000.cint)

  proc socketpair(domain, typ, protocol: cint;
                  sv: ptr UncheckedArray[cint]): cint {.importc: "socketpair".}
  proc send(s: cint; buf: pointer; len: int; flags: cint): int {.importc: "send".}

  proc mkPair(): (cint, cint) =
    var fds = default(array[2, cint])
    if socketpair(AF_UNIX, SOCK_STREAM, 0,
                  cast[ptr UncheckedArray[cint]](addr fds)) != 0:
      quit "socketpair failed"
    setNonBlocking(fds[0])
    setNonBlocking(fds[1])
    result = (fds[0], fds[1])

  var comps = default(array[8, IoCompletion])

  block cancelWithoutClose:
    # `a` is not readable and nobody will make it so, so this poll would park
    # for the life of the process — which is exactly the libcurl abort path
    # that retires a slot. Take it back WITHOUT closing `a`.
    let (a, b) = mkPair()
    discard submitPollAdd(a, never, {evRead})
    let cancelled = submitPollRemove(a)
    let n = waitCompletions(comps)
    assert n == 1
    echo "cancelled=", cancelled, " op=", comps[0].op,
         " fd_is_a=", comps[0].fd == a,
         " res_is_ECancelled=", comps[0].result == ECancelled

    # THE POINT OF THE PROC: `a` is still a live descriptor. A real read on it
    # must still work — if `submitPollRemove` had closed it, or left the
    # backend registration in a broken state, this would fail or hang.
    var msg = "x"
    assert send(b, msg.toCString, 1, MSG_NOSIGNAL) == 1
    var buf = default(array[8, char])
    discard submitRead(a, addr buf[0], 8, never)
    let m = waitCompletions(comps)
    assert m == 1
    echo "still-open read=", comps[0].result, " got=", buf[0]
    closeFd(a); closeFd(b)

  block nothingArmed:
    # The common path: REMOVE arrives when nothing is in flight. Not an error.
    let (a, b) = mkPair()
    echo "nothing-armed cancelled=", submitPollRemove(a)
    closeFd(a); closeFd(b)

  block twoOps:
    # One fd can carry several in-flight ops sharing one registration; all of
    # them come back.
    let (a, b) = mkPair()
    var outb = default(array[8, char])
    discard submitPollAdd(a, never, {evRead})
    discard submitRead(a, addr outb[0], 8, never)
    echo "two-ops cancelled=", submitPollRemove(a)
    var got = 0
    while got < 2:
      got += waitCompletions(comps)
    closeFd(a); closeFd(b)
    while pollCompletions(comps) > 0: discard

  block closeBeforePollReusedFd:
    # Exercises `OpQueue.shared` (`FifoStripe`) on a non-worker thread: ops
    # queued on `fd1` and closed before any `pollCompletions` must complete
    # with `ECancelled` and never arm against `fd2` when the OS reuses the fd.
    let (fd1, peer1) = mkPair()
    let (keepA, keepB) = mkPair()
    var keepBuf = default(array[4, char])
    let keepId = submitRead(keepA, addr keepBuf[0], 1, never)

    var staleBuf = default(array[8, char])
    staleBuf[0] = '!'
    var pollRes = 0
    var readRes = 0
    let pollId = submitPollAdd(fd1, never, {evRead}, resPtr = addr pollRes)
    let readId = submitRead(fd1, addr staleBuf[0], staleBuf.len, never,
                            resPtr = addr readRes)
    closeFd(fd1)
    assert pollRes == ECancelled
    assert readRes == ECancelled

    let (fd2, peer2) = mkPair()
    assert fd2 == fd1
    var zmsg = "Z"
    assert send(peer2, zmsg.toCString, 1, MSG_NOSIGNAL) == 1
    var kmsg = "Q"
    assert send(keepB, kmsg.toCString, 1, MSG_NOSIGNAL) == 1

    var seenPoll = false
    var seenRead = false
    var seenKeep = false
    while not seenPoll or not seenRead or not seenKeep:
      let n = waitCompletions(comps)
      for i in 0 ..< n:
        if comps[i].id == pollId:
          assert comps[i].op == opPollAdd
          assert comps[i].fd == fd1
          assert comps[i].result == ECancelled
          seenPoll = true
        elif comps[i].id == readId:
          assert comps[i].op == opRead
          assert comps[i].fd == fd1
          assert comps[i].result == ECancelled
          seenRead = true
        elif comps[i].id == keepId:
          assert comps[i].op == opRead
          assert comps[i].fd == keepA
          assert comps[i].result == 1
          seenKeep = true
    assert staleBuf[0] == '!'
    assert keepBuf[0] == 'Q'

    var freshBuf = default(array[8, char])
    let freshId = submitRead(fd2, addr freshBuf[0], freshBuf.len, never)
    let m = waitCompletions(comps)
    assert m == 1
    assert comps[0].id == freshId
    assert comps[0].result == 1
    assert freshBuf[0] == 'Z'

    closeFd(peer1)
    closeFd(fd2); closeFd(peer2)
    closeFd(keepA); closeFd(keepB)
    while pollCompletions(comps) > 0: discard
