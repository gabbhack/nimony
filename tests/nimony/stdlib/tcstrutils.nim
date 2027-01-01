import std/[assertions, cstrutils, syncio, widestrs]

assert startsWith(cstring"Hello, Nimion", cstring"Hello")
assert not startsWith(cstring"Hello, Nimion", cstring"Nimion")
assert startsWith(cstring"Hello", cstring"")
assert not startsWith(cstring"", cstring"Hello")

assert endsWith(cstring"Hello, Nimion", cstring"Nimion")
assert not endsWith(cstring"Hello, Nimion", cstring"Hello")
assert endsWith(cstring"Hello", cstring"")
assert not endsWith(cstring"", cstring"Hello")
assert not endsWith(cstring"Hi", cstring"Hello")

assert cmpIgnoreStyle(cstring"hello", cstring"H_e_L_Lo") == 0
assert cmpIgnoreStyle(cstring"hello", cstring"hello_") == 0
assert cmpIgnoreStyle(cstring"a", cstring"b") < 0
assert cmpIgnoreStyle(cstring"b", cstring"a") > 0

assert cmpIgnoreCase(cstring"hello", cstring"HeLLo") == 0
assert cmpIgnoreCase(cstring"echo", cstring"hello") < 0
assert cmpIgnoreCase(cstring"yellow", cstring"hello") > 0

block widestrsTests:
  # Empty, short inline, medium inline (14 bytes), static literal (>= 15 bytes),
  # heap string, and multibyte UTF-8 (2-byte, 3-byte BMP, 4-byte surrogate pair).
  var emptyStr = ""
  let wEmpty = newWideCString(emptyStr)
  assert wEmpty.len == 0
  assert $wEmpty == ""

  let shortStr = "hello"
  let wShort = newWideCString(shortStr)
  assert wShort.len == 5
  assert $wShort == "hello"

  var medStr = "0123456"
  medStr.add "789ABCD" # 14-byte medium inline string
  let memBeforeMed = getOccupiedMem()
  block:
    let wMed = newWideCString(medStr)
    assert wMed.len == 14
    assert $wMed == "0123456789ABCD"
  # Converting medStr must not promote/mutate medStr onto the heap:
  assert getOccupiedMem() == memBeforeMed

  var staticLit = "static literal longer than fourteen bytes!"
  let rawBefore = readRawData(staticLit)
  let memBeforeStatic = getOccupiedMem()
  block:
    let wStatic = newWideCString(staticLit)
    assert wStatic.len == staticLit.len
    assert $wStatic == staticLit
  # Static string literal must remain static without heap cloning:
  assert readRawData(staticLit) == rawBefore
  assert getOccupiedMem() == memBeforeStatic

  let utf8Sample = "Aé€𐍈!" # 1B + 2B + 3B + 4B (UTF-16 surrogate pair) + 1B
  let wUtf8 = newWideCString(utf8Sample)
  assert wUtf8.len == 6 # 4 BMP code units + 2 surrogate code units
  assert $wUtf8 == utf8Sample

  let wNull = newWideCString(cstring(nil))
  assert wNull.len == 0
  assert $wNull == ""

echo "ok"
