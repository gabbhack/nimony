import std/[assertions, memfiles, files, syncio, tempfiles]
when not defined(windows):
  import std/posix/posix

when not defined(windows):
  # TODO: enable it on windows
  block basicReadAndDoubleClose:
    let fd0Before = pcall(fcntl(0'i32, F_GETFL, 0'i32))
    try:
      # (a) Closing a default / unopened MemFile must NOT close fd 0 (stdin)
      var unopened = default(MemFile)
      unopened.close()
      assert pcall(fcntl(0'i32, F_GETFL, 0'i32)) == fd0Before

      var zeroSeq = newSeq[MemFile](1)
      zeroSeq[0].close()
      assert pcall(fcntl(0'i32, F_GETFL, 0'i32)) == fd0Before

      # (b) Normal open + double close() must NOT raise, close fd 0, or close a reused fd
      var f = memfiles.open("tests/nimony/stdlib/file_for_reading_test.txt", allowRemap = true)
      let s = cast[cstring](f.mem).fromCString(f.size)
      assert s == "Test text\n"
      f.close()

      var samplePath = "tests/nimony/stdlib/file_for_reading_test.txt"
      let victimFd = cint(pcall(posix.open(samplePath.toCString(), O_RDONLY)))
      assert victimFd >= 0'i32
      f.close() # second close must be a no-op
      assert pcall(fcntl(0'i32, F_GETFL, 0'i32)) == fd0Before
      assert pcall(fcntl(victimFd, F_GETFL, 0'i32)) >= 0
      discard close(victimFd)
    except:
      assert false

  block emptyZeroByteFile:
    # (c) Opening a 0-byte file succeeds with mf.size == 0 and mf.mem == nil
    try:
      let (tf, emptyPath) = createTempFile("nimony_tmemfiles_empty_", ".dat")
      close(tf)
      try:
        var mf = memfiles.open($emptyPath)
        assert mf.size == 0
        assert mf.mem == nil
        mf.close()
        mf.close()

        var mfRemap = memfiles.open($emptyPath, allowRemap = true)
        assert mfRemap.size == 0
        assert mfRemap.mem == nil
        mfRemap.close()
        mfRemap.close()
      except:
        discard tryRemoveFile(emptyPath)
        assert false
      discard tryRemoveFile(emptyPath)
    except:
      assert false

  block pageAlignedOffset:
    # (d) Page-aligned offset > 0 maps totalSize - offset bytes and reads expected slice
    # 65536 is a multiple of 4 KiB, 16 KiB, and 64 KiB OS page sizes across architectures.
    const Off = 65536
    const TailPayload = "OFFSET_MARKER_0123456789"
    const TotalSize = Off + TailPayload.len + 100
    try:
      var (tf, offsetPath) = createTempFile("nimony_tmemfiles_offset_", ".dat")
      var content = newString(TotalSize)
      for i in 0 ..< Off:
        content[i] = 'A'
      for i in 0 ..< TailPayload.len:
        content[Off + i] = TailPayload[i]
      for i in Off + TailPayload.len ..< TotalSize:
        content[i] = 'Z'
      tf.write(content)
      close(tf)
      try:
        var mf = memfiles.open($offsetPath, offset = Off)
        assert mf.size == TotalSize - Off
        let prefix = cast[cstring](mf.mem).fromCString(TailPayload.len)
        assert prefix == TailPayload
        let tailCh = cast[ptr UncheckedArray[char]](mf.mem)[mf.size - 1]
        assert tailCh == 'Z'
        mf.close()

        # Offset beyond EOF must fail cleanly with ValueError
        var rejected = false
        try:
          var bad = memfiles.open($offsetPath, offset = Off * 2)
          bad.close()
        except ErrorCode as e:
          rejected = (e == ValueError)
        assert rejected
      except:
        discard tryRemoveFile(offsetPath)
        assert false
      discard tryRemoveFile(offsetPath)
    except:
      assert false
