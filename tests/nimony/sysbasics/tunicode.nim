import std/unicode
import std/assertions

func asRune(s: string): Rune =
  ## Compile-time conversion proc for converting string literals to a Rune
  ## value. Returns the first Rune of the specified string.
  ##
  ## Shortcuts code like ``"å".runeAt(0)`` to ``"å".asRune`` and returns a
  ## compile-time constant.
  if s.len == 0: Rune(0)
  else: s.runeAt(0)

let
  someString = "öÑ"
  someRunes = toRunes(someString)
  compared = (someString == $someRunes)
assert compared == true

func testReplacements(word: string): string =
  case word
  of "two":
    return "2"
  of "foo":
    return "BAR"
  of "βeta":
    return "beta"
  of "alpha":
    return "αlpha"
  else:
    return "12345"

assert translate("two not alpha foo βeta", testReplacements) == "2 12345 αlpha BAR beta"
assert translate("  two not foo βeta  ", testReplacements) == "  2 12345 BAR beta  "

assert title("foo bar") == "Foo Bar"
assert title("αlpha βeta γamma") == "Αlpha Βeta Γamma"
assert title("") == ""

assert capitalize("βeta") == "Βeta"
assert capitalize("foo") == "Foo"
assert capitalize("") == ""

assert swapCase("FooBar") == "fOObAR"
assert swapCase(" ") == " "
assert swapCase("Αlpha Βeta Γamma") == "αLPHA βETA γAMMA"
assert swapCase("a✓B") == "A✓b"
assert swapCase("Јамогујестистаклоитоминештети") == "јАМОГУЈЕСТИСТАКЛОИТОМИНЕШТЕТИ"
assert swapCase("ὕαλονϕαγεῖνδύναμαιτοῦτοοὔμεβλάπτει") == "ὝΑΛΟΝΦΑΓΕῖΝΔΎΝΑΜΑΙΤΟῦΤΟΟὔΜΕΒΛΆΠΤΕΙ"
assert swapCase("Կրնամապակիուտեևինծիանհանգիստչըներ") == "կՐՆԱՄԱՊԱԿԻՈՒՏԵևԻՆԾԻԱՆՀԱՆԳԻՍՏՉԸՆԵՐ"
assert swapCase("") == ""

assert isAlpha("r")
assert isAlpha("α")
assert isAlpha("ϙ")
assert isAlpha("ஶ")
assert isAlpha("网")
assert(not isAlpha("$"))
assert(not isAlpha(""))

assert isAlpha("Βeta")
assert isAlpha("Args")
assert isAlpha("𐌼𐌰𐌲𐌲𐌻𐌴𐍃𐍄𐌰𐌽")
assert isAlpha("ὕαλονϕαγεῖνδύναμαιτοῦτοοὔμεβλάπτει")
assert isAlpha("Јамогујестистаклоитоминештети")
assert isAlpha("Կրնամապակիուտեևինծիանհանգիստչըներ")
assert isAlpha("编程语言")
assert(not isAlpha("$Foo✓"))
assert(not isAlpha("⠙⠕⠑⠎⠝⠞"))

assert isSpace("\t")
assert isSpace("\l")
assert(not isSpace("Β"))
assert(not isSpace("Βeta"))

assert isSpace("\t\l \v\r\f")
assert isSpace("       ")
assert(not isSpace(""))
assert(not isSpace("ΑΓc   \td"))

assert(not isLower(' '.Rune))

assert(not isUpper(' '.Rune))

assert toUpper("Γ") == "Γ"
assert toUpper("b") == "B"
assert toUpper("α") == "Α"
assert toUpper("✓") == "✓"
assert toUpper("ϙ") == "Ϙ"
assert toUpper("") == ""

assert toUpper("ΑΒΓ") == "ΑΒΓ"
assert toUpper("AAccβ") == "AACCΒ"
assert toUpper("A✓$β") == "A✓$Β"

assert toLower("a") == "a"
assert toLower("γ") == "γ"
assert toLower("Γ") == "γ"
assert toLower("4") == "4"
assert toLower("Ϙ") == "ϙ"
assert toLower("") == ""

assert toLower("abcdγ") == "abcdγ"
assert toLower("abCDΓ") == "abcdγ"
assert toLower("33aaΓ") == "33aaγ"

assert reversed("Reverse this!") == "!siht esreveR"
assert reversed("先秦兩漢") == "漢兩秦先"
assert reversed("as⃝df̅") == "f̅ds⃝a"
assert reversed("a⃞b⃞c⃞") == "c⃞b⃞a⃞"
assert reversed("ὕαλονϕαγεῖνδύναμαιτοῦτοοὔμεβλάπτει") == "ιετπάλβεμὔοοτῦοτιαμανύδνῖεγαϕνολαὕ"
assert reversed("Јамогујестистаклоитоминештети") == "итетшенимотиолкатситсејугомаЈ"
assert reversed("Կրնամապակիուտեևինծիանհանգիստչըներ") == "րենըչտսիգնահնաիծնիևետւոիկապամանրԿ"
assert len(toRunes("as⃝df̅")) == runeLen("as⃝df̅")
const test = "as⃝"
assert lastRune(test, test.len-1)[1] == 3
assert graphemeLen("è", 0) == 2

# test for rune positioning and runeSubStr()
let s = "Hänsel  ««: 10,00€"

var t = ""
for c in s.utf8:
  t.add c

assert(s == t)

when false:
  assert(runeReverseOffset(s, 1) == (20, 18))
  assert(runeReverseOffset(s, 19) == (-1, 18))

assert(runeStrAtPos(s, 0) == "H")
assert(runeSubStr(s, 0, 1) == "H")
assert(runeStrAtPos(s, 10) == ":")
assert(runeSubStr(s, 10, 1) == ":")
assert(runeStrAtPos(s, 9) == "«")
assert(runeSubStr(s, 9, 1) == "«")
assert(runeStrAtPos(s, 17) == "€")
assert(runeSubStr(s, 17, 1) == "€")
# echo runeStrAtPos(s, 18) # index error

assert(runeSubStr(s, 0) == "Hänsel  ««: 10,00€")
assert(runeSubStr(s, -18) == "Hänsel  ««: 10,00€")
assert(runeSubStr(s, 10) == ": 10,00€")
assert(runeSubStr(s, 18) == "")
assert(runeSubStr(s, 0, 10) == "Hänsel  ««")

assert(runeSubStr(s, 12) == "10,00€")
assert(runeSubStr(s, -6) == "10,00€")

assert(runeSubStr(s, 12, 5) == "10,00")
assert(runeSubStr(s, 12, -1) == "10,00")
assert(runeSubStr(s, -6, 5) == "10,00")
assert(runeSubStr(s, -6, -1) == "10,00")

assert(runeSubStr(s, 0, 100) == "Hänsel  ««: 10,00€")
assert(runeSubStr(s, -100, 100) == "Hänsel  ««: 10,00€")
assert(runeSubStr(s, 0, -100) == "")
assert(runeSubStr(s, 100, -100) == "")

block splitTests:
  let s = " this is an example  "
  let s2 = ":this;is;an:example;;"
  let s3 = ":this×is×an:example××"
  assert s.split() == @["", "this", "is", "an", "example", "", ""]
  # assert s2.split(seps = [':'.Rune, ';'.Rune]) == @["", "this", "is", "an",
  #     "example", "", ""]
  # assert s3.split(seps = [':'.Rune, "×".asRune]) == @["", "this", "is",
  #     "an", "example", "", ""]
  assert s.split(maxsplit = 4) == @["", "this", "is", "an", "example  "]
  # assert s.split(' '.Rune, maxsplit = 1) == @["", "this is an example  "]
  # assert s3.split("×".runeAt(0)) == @[":this", "is", "an:example", "", ""]

block: # splitWhitespace skips whitespace runs and the ends, as in Nim 2
  assert splitWhitespace("  foo \t bar  baz  ") == @["foo", "bar", "baz"]
  assert splitWhitespace("añyóng\u3000\u2003hÃllo") == @["añyóng", "hÃllo"]
  assert splitWhitespace("") == newSeq[string]()
  assert splitWhitespace(" \t\u3000") == newSeq[string]()
  assert splitWhitespace("one") == @["one"]
  # a truncated sequence at the end is kept, not read past
  assert splitWhitespace("a \xE2") == @["a", "\xE2"]

block: # split keeps a truncated sequence at the end, as in Nim 2
  assert split("a\xE2") == @["a\xE2"]
  assert split("a b\xF0\x9F") == @["a", "b\xF0\x9F"]
  assert split("a;\xE2", ";".runeAt(0)) == @["a", "\xE2"]
  assert split("ab\xE2\x82", @[Rune(0x20AC)]) == @["ab\xE2\x82"]
  assert split("a b\xF0\x9F", maxsplit = 2) == @["a", "b\xF0\x9F"]
  let big = "a b\xF0\x9FSECRET"
  assert split(big.toOpenArray(0, 4)) == @["a", "b\xF0\x9F"]
  var words: seq[string] = @[]
  for w in splitWhitespace("a \xE2"): words.add w
  assert words == @["a", "\xE2"]

block stripTests:
  assert(strip("") == "")
  assert(strip(" ") == "")
  assert(strip("y") == "y")
  assert(strip("  foofoofoo  ") == "foofoofoo")
  assert(strip("sfoofoofoos", runes = toOpenArray(['s'.Rune], 0, 0)) == "foofoofoo")

  block:
    let stripTestRunes = ['b'.Rune, 'a'.Rune, 'r'.Rune]
    assert(strip("barfoofoofoobar", runes = toOpenArray(stripTestRunes, 0, stripTestRunes.len-1)) == "foofoofoo")
    assert(strip("sfoofoofoos", leading = false, runes = toOpenArray(['s'.Rune], 0, 0)) == "sfoofoofoo")
    assert(strip("sfoofoofoos", trailing = false, runes = toOpenArray(['s'.Rune], 0, 0)) == "foofoofoos")

  block:
    let stripTestRunes = ["«".asRune, "»".asRune]
    assert(strip("«TEXT»", runes = toOpenArray(stripTestRunes, 0, len(stripTestRunes)-1)) == "TEXT")
    assert(strip("copyright©", leading = false, runes = toOpenArray(["©".asRune], 0, 0)) == "copyright")
    assert(strip("¿Question?", trailing = false, runes = toOpenArray(["¿".asRune], 0, 0)) == "Question?")
    assert(strip("×text×", leading = false, runes = toOpenArray(["×".asRune], 0, 0)) == "×text")
    assert(strip("×text×", trailing = false, runes = toOpenArray(["×".asRune], 0, 0)) == "text×")

block repeatTests:
  assert repeat('c'.Rune, 5) == "ccccc"
  assert repeat("×".asRune, 5) == "×××××"

block alignTests:
  assert align("abc", 4) == " abc"
  assert align("a", 0) == "a"
  assert align("1232", 6) == "  1232"
  assert align("1232", 6, '#'.Rune) == "##1232"
  assert align("1232", 6, "×".asRune) == "××1232"
  assert alignLeft("abc", 4) == "abc "
  assert alignLeft("a", 0) == "a"
  assert alignLeft("1232", 6) == "1232  "
  assert alignLeft("1232", 6, '#'.Rune) == "1232##"
  assert alignLeft("1232", 6, "×".asRune) == "1232××"

block differentSizes:
  # upper and lower variants have different number of bytes
  assert toLower("AẞC") == "aßc"
  assert toLower("ȺẞCD") == "ⱥßcd"
  assert toUpper("ⱥbc") == "ȺBC"
  assert toUpper("rsⱦuv") == "RSȾUV"
  assert swapCase("ⱥbCd") == "ȺBcD"
  assert swapCase("XyꟆaB") == "xYᶎAb"
  assert swapCase("aᵹcᲈd") == "AꝽCꙊD"

block: # bug #17768
  let s1 = "abcdef"
  let s2 = "abcdéf"

  assert s1.runeSubStr(0, -1) == "abcde"
  assert s2.runeSubStr(0, -1) == "abcdé"

block: # a truncated multibyte sequence at the end is clamped, as in Nim 2
  assert "ab\xE2\x82".runeStrAtPos(2) == "\xE2\x82"
  let big = "ab\xE2\x82SECRET"
  assert big.toOpenArray(0, 3).runeStrAtPos(2) == "\xE2\x82"

block: # exhaustive ASCII 0..127 + negative rune parity
  for code in 0 .. 127:
    let r = Rune(code)
    let isUp = code >= ord('A') and code <= ord('Z')
    let isLo = code >= ord('a') and code <= ord('z')
    let isSp = code == 0x20 or (code >= 0x09 and code <= 0x0D)
    assert isUpper(r) == isUp
    assert isLower(r) == isLo
    assert isAlpha(r) == (isUp or isLo)
    assert isWhiteSpace(r) == isSp
    assert toLower(r) == (if isUp: Rune(code + 32) else: r)
    assert toUpper(r) == (if isLo: Rune(code - 32) else: r)
  let neg = Rune(-1)
  assert not isUpper(neg)
  assert not isLower(neg)
  assert not isAlpha(neg)
  assert not isWhiteSpace(neg)
  assert toLower(neg) == neg
  assert toUpper(neg) == neg

block: # toRunes / $(seq[Rune]) / add(Rune) on SSO, heap, multi-byte & invalid runes
  let emptyRunes: seq[Rune] = @[]
  assert $emptyRunes == ""
  assert toRunes("").len == 0
  let mixed = "Hello, Мир! 日本語 🚀 0123456789"
  let rs = toRunes(mixed)
  assert rs.len == mixed.runeLen
  assert $rs == mixed
  let asciiLong = "TheQuickBrownFoxJumpsOverTheLazyDog0123456789"
  assert toLower(asciiLong) == "thequickbrownfoxjumpsoverthelazydog0123456789"
  assert toUpper(asciiLong) == "THEQUICKBROWNFOXJUMPSOVERTHELAZYDOG0123456789"
  assert swapCase(asciiLong) == "tHEqUICKbROWNfOXjUMPSoVERtHElAZYdOG0123456789"
  assert title("hello world\tfoo\nbar αlpha βeta") == "Hello World\tFoo\nBar Αlpha Βeta"
  var built = ""
  built.add Rune('A')
  built.add "€".runeAt(0)
  built.add "🚀".runeAt(0)
  built.add Rune(-1) # ignored like fastToUTF8Copy
  assert built == "A€🚀"
  assert $(@[Rune('x'), Rune(-1), "ö".runeAt(0)]) == "xö"

func ctfeUnicodeCheck(): (string, string, int, string) =
  var s1 = "ab"
  s1.add Rune(0x00E4)
  var s2 = "long_heap_prefix_for_unicode_add_"
  for r in toRunes("ΑΒΓΔΕ"):
    s2.add r
  let longText = "Αlpha Βeta Γamma Δelta Εpsilon Ζeta Ηta Θeta Ιota Κappa Λambda"
  let rs = toRunes(longText)
  result = (s1, s2, rs.len, $rs)

const
  CtfeUniCheck = ctfeUnicodeCheck()
  CtfeUniLowerSso = toLower("AbγδΕ")
  CtfeUniUpperSso = toUpper("AbγδΕ")
  CtfeUniLowerLong = toLower("Αlpha Βeta Γamma Δelta Εpsilon Ζeta Ηta Θeta Ιota Κappa Λambda")
  CtfeUniUpperLong = toUpper("Αlpha Βeta Γamma Δelta Εpsilon Ζeta Ηta Θeta Ιota Κappa Λambda")
  CtfeUniSwapLong = swapCase("Αlpha Βeta Γamma Δelta Εpsilon")
  CtfeUniTitleLong = title("αlpha βeta γamma δelta εpsilon ζeta")
  CtfeUniPreds = isAlpha(Rune('A')) and isAlpha(Rune(0x03B1)) and not isAlpha(Rune('9')) and
                 isWhiteSpace(Rune(' ')) and isWhiteSpace(Rune(0x00A0)) and not isWhiteSpace(Rune('x'))

when CtfeUniCheck[0] == "abä" and
     CtfeUniCheck[1] == "long_heap_prefix_for_unicode_add_ΑΒΓΔΕ" and
     CtfeUniCheck[2] == 62 and
     CtfeUniCheck[3] == "Αlpha Βeta Γamma Δelta Εpsilon Ζeta Ηta Θeta Ιota Κappa Λambda" and
     CtfeUniLowerSso == "abγδε" and CtfeUniUpperSso == "ABΓΔΕ" and
     CtfeUniLowerLong == "αlpha βeta γamma δelta εpsilon ζeta ηta θeta ιota κappa λambda" and
     CtfeUniUpperLong == "ΑLPHA ΒETA ΓAMMA ΔELTA ΕPSILON ΖETA ΗTA ΘETA ΙOTA ΚAPPA ΛAMBDA" and
     CtfeUniSwapLong == "αLPHA βETA γAMMA δELTA εPSILON" and
     CtfeUniTitleLong == "Αlpha Βeta Γamma Δelta Εpsilon Ζeta" and
     CtfeUniPreds:
  const CtfeUnicodeOk = true
else:
  const CtfeUnicodeOk = false

block: # CTFE regression check
  assert CtfeUnicodeOk
