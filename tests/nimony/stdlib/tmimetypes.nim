import std/[assertions, mimetypes, syncio]

block:
  var m = newMimetypes()
  assert m.getMimetype("mp4") == "video/mp4"
  assert m.getMimetype(".mp4") == "video/mp4"
  assert m.getMimetype("MP4") == "video/mp4"
  assert m.getMimetype(".MP4") == "video/mp4"
  assert m.getMimetype("json") == "application/json"
  assert m.getMimetype("nim") == "text/nim"
  assert m.getMimetype("nimble") == "text/nimble"
  assert m.getMimetype("nimf") == "text/nim"
  assert m.getMimetype("nims") == "text/nim"

  assert m.getExt("application/json") == "json"
  assert m.getExt("text/html") == "html"
  assert m.getExt("TEXT/HTML") == "html"
  assert m.getExt("text/plain") == "txt"

  assert m.getMimetype("") == "text/plain"
  assert m.getMimetype("INVALID") == "text/plain"
  assert m.getMimetype("invalid", "application/octet-stream") ==
    "application/octet-stream"
  assert m.getExt("") == "txt"
  assert m.getExt("INVALID/NONEXISTENT") == "txt"
  assert m.getExt("invalid/nonexistent", "bin") == "bin"

block:
  var a = newMimetypes()
  var b = newMimetypes()
  a.register(ext = "fakext", mimetype = "text/fakelang")
  assert a.getMimetype("fakext") == "text/fakelang"
  assert a.getMimetype("FaKeXT") == "text/fakelang"
  assert a.getExt("TEXT/FAKELANG") == "fakext"
  assert b.getMimetype("fakext") == "text/plain"

  a.register(ext = "fakext", mimetype = "application/x-fake")
  assert a.getMimetype("fakext") == "application/x-fake"
  assert a.getExt("application/x-fake") == "fakext"
  assert a.getExt("text/fakelang") == "txt"

  # Registering a second ext for an existing mimetype keeps the first-match ext.
  a.register(ext = "html2", mimetype = "text/html")
  assert a.getMimetype("html2") == "text/html"
  assert a.getExt("text/html") == "html"

  # Overwriting the first-match ext ("html") falls through to the next ("htm").
  a.register(ext = "HTML", mimetype = "application/x-custom-html")
  assert a.getMimetype(".html") == "application/x-custom-html"
  assert a.getExt("application/x-custom-html") == "html"
  assert a.getExt("text/html") == "htm"

  # Overwriting an earlier ext ("ez", index 0) to take an existing mimetype makes it win first-match.
  a.register(ext = "ez", mimetype = "video/mp4")
  assert a.getExt("video/mp4") == "ez"

  # Re-registering same mapping is idempotent.
  a.register(ext = "ez", mimetype = "VIDEO/MP4")
  assert a.getExt("video/mp4") == "ez"

block:
  # Verify duplicate-key entries in `const mimes` match OrderedTable first-match semantics.
  let m = newMimetypes()
  assert m.getMimetype("wmz") == "application/x-msmetafile"
  assert m.getExt("application/x-ms-wmz") == "txt"
  assert m.getExt("application/x-msmetafile") == "wmz"
  assert m.getMimetype("sub") == "text/vnd.dvb.subtitle"
  assert m.getExt("image/vnd.dvb.subtitle") == "txt"
  assert m.getExt("text/vnd.dvb.subtitle") == "sub"

  # Edge cases for leading dots and mixed case.
  assert m.getMimetype(".") == "text/plain"
  assert m.getMimetype("..mp4") == "text/plain"
  assert m.getMimetype(".HTML") == "text/html"
  assert m.getExt("Text/Plain") == "txt"
  assert m.getExt("image/jpeg") == "jpeg"
  assert m.getExt("video/mp4") == "mp4"

block:
  var empty: MimeDB = MimeDB()
  assert empty.getMimetype("txt") == "text/plain"
  assert empty.getExt("text/plain") == "txt"
  empty.register("custom", "application/x-custom")
  assert empty.getMimetype(".CUSTOM") == "application/x-custom"
  assert empty.getExt("APPLICATION/X-CUSTOM") == "custom"

assert mimes.len > 500
assert mimes[0][0] == "ez"
assert mimes[0][1] == "application/andrew-inset"

# --- CTFE (compile-time) evaluation of MimeDB ---
func ctfeMimetypesCheck(): bool =
  var m = newMimetypes()
  if m.getMimetype("html") != "text/html": return false
  if m.getMimetype(".MP4") != "video/mp4": return false
  if m.getExt("text/html") != "html": return false
  if m.getExt("VIDEO/MP4") != "mp4": return false
  m.register("HTML", "application/x-ctfe")
  if m.getMimetype("html") != "application/x-ctfe": return false
  if m.getExt("application/x-ctfe") != "html": return false
  if m.getExt("text/html") != "htm": return false
  true

const CtfeMimetypesOk = ctfeMimetypesCheck()
when not CtfeMimetypesOk:
  {.error: "CTFE mimetypes check failed".}
assert CtfeMimetypesOk

echo "mimetypes: ok"
