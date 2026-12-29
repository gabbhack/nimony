import std/[assertions, envvars, files, os, paths, syncio]
import std/crypto/[x509, certstore]

const Roots = slurp("certs/roots.pem")

proc main() =
  # whatever the machine trusts: CI runners and desktops alike have roots
  let sys1 = loadSystemTrustStore()
  echo sys1.roots.len > 0

  # Repeated calls return cached store; mutating the returned copy does not affect the cache.
  var sysMut = loadSystemTrustStore()
  assert sysMut.roots.len == sys1.roots.len
  assert sysMut.system == sys1.system
  sysMut.roots.setLen 0
  let sys2 = loadSystemTrustStore()
  assert sys2.roots.len == sys1.roots.len

  # a bundle file (`SSL_CERT_FILE`): exactly its certificates, in order
  var expected = TrustStore(roots: @[])
  let n = expected.addPem(Roots)
  let s = loadTrustStore("tests/nimony/crypto/certs/roots.pem", "")
  echo s.roots.len == n
  var same = true
  for i in 0 ..< n:
    if s.roots[i].der != expected.roots[i].der: same = false
  echo same

  # a directory (`SSL_CERT_DIR`): every file in it, each certificate once
  let d = loadTrustStore("", "tests/nimony/crypto/certs")
  var dup = false
  for i in 0 ..< d.roots.len:
    for j in i + 1 ..< d.roots.len:
      if d.roots[i].der == d.roots[j].der: dup = true
  echo d.roots.len > n, " ", dup

  # SSL_CERT_FILE / SSL_CERT_DIR runtime overrides invalidate the cache cleanly.
  let hadFile = existsEnv("SSL_CERT_FILE")
  let oldFile = if hadFile: getEnv("SSL_CERT_FILE") else: ""
  let hadDir = existsEnv("SSL_CERT_DIR")
  let oldDir = if hadDir: getEnv("SSL_CERT_DIR") else: ""
  let dupBundle = getTempDir() / "nimony_tcertstore_dup.pem"
  try:
    writeFile(dupBundle, Roots & "\n" & Roots)
    # Single PEM file containing duplicate certificates still deduplicates.
    let dedup = loadTrustStore(dupBundle, "")
    assert dedup.roots.len == n, "dedup len mismatch"

    delEnv("SSL_CERT_DIR")
    putEnv("SSL_CERT_FILE", "tests/nimony/crypto/certs/roots.pem")
    let env1 = loadSystemTrustStore()
    assert env1.roots.len == n, "env1 len mismatch"
    assert not env1.system, "env1 should not be system"
    let env1b = loadSystemTrustStore()
    assert env1b.roots.len == n, "env1b len mismatch"

    putEnv("SSL_CERT_FILE", "tests/nimony/crypto/certs/example.com.pem")
    let env2 = loadSystemTrustStore()
    assert env2.roots.len > 0, "env2 empty"
    assert env2.roots[0].der != env1.roots[0].der, "env2 same as env1"

    delEnv("SSL_CERT_FILE")
    putEnv("SSL_CERT_DIR", "tests/nimony/crypto/certs")
    let envDir = loadSystemTrustStore()
    assert envDir.roots.len == d.roots.len, "envDir len mismatch"

    if hadFile: putEnv("SSL_CERT_FILE", oldFile) else: delEnv("SSL_CERT_FILE")
    if hadDir: putEnv("SSL_CERT_DIR", oldDir) else: delEnv("SSL_CERT_DIR")
    let restored = loadSystemTrustStore()
    assert restored.roots.len == sys1.roots.len, "restored len mismatch"
    assert restored.system == sys1.system, "restored system mismatch"
  except ErrorCode:
    quit "tcertstore: unexpected ErrorCode"
  finally:
    try:
      if hadFile: putEnv("SSL_CERT_FILE", oldFile) else: delEnv("SSL_CERT_FILE")
      if hadDir: putEnv("SSL_CERT_DIR", oldDir) else: delEnv("SSL_CERT_DIR")
    except ErrorCode:
      discard
    discard tryRemoveFile(path(dupBundle))

main()
