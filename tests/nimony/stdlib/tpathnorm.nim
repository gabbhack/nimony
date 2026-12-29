import std/pathnorm
import std/assertions

import std/private/osseps
import std/syncio

when doslikeFileSystem:
  block: # / -> /
    var state = 0
    var result: string = ""
    addNormalizePath("//?/c:/./foo//bar/../baz", result, state, '/')
    assert result == "//?/c:/foo/baz"
    addNormalizePath("me", result, state, '/')
    assert result == "//?/c:/foo/baz/me"

  block: # / -> \
    var state = 0
    var result: string = ""
    addNormalizePath(r"//?/c:/./foo//bar/../baz", result, state, '\\')
    assert result == r"\\?\c:\foo\baz"
    addNormalizePath("me", result, state, '\\')
    assert result == r"\\?\c:\foo\baz\me"

  # block: # Append path component to UNC drive
  #   var state = 0
  #   var result: string = ""
  #   addNormalizePath(r"//?/c:", result, state, '\\')
  #   echo result
  #   assert result == r"\\?\c:"
    # addNormalizePath("Users", result, state, '\\')
    # assert result == r"\\?\c:\Users"
    # addNormalizePath("me", result, state, '\\')
    # assert result == r"\\?\c:\Users\me"
else:
  block:
    assert normalizePath("./foo//bar/../baz") == "foo/baz"
    assert normalizePath("/a/b/c/../../d/./e//f") == "/a/d/e/f"
    assert normalizePath("../../a/b/../c") == "../../a/c"
    assert normalizePath("foo/..") == "."
    assert normalizePath("") == ""
    var state = 0
    var res = ""
    addNormalizePath("/usr/local/share", res, state, '/')
    addNormalizePath("../bin/nimony", res, state, '/')
    assert res == "/usr/local/bin/nimony"

const
  CtfeNormSso = normalizePath("./foo//bar/../baz", '/')
  CtfeNormLong = normalizePath("/very/long/directory/path/segment_one/segment_two/../segment_three/./file.nim", '/')

when CtfeNormSso == "foo/baz" and
     CtfeNormLong == "/very/long/directory/path/segment_one/segment_three/file.nim":
  const CtfePathnormOk = true
else:
  const CtfePathnormOk = false

block: # CTFE regression check
  assert CtfePathnormOk
