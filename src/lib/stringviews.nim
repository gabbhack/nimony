#       Nif library
# (c) Copyright 2024 Andreas Rumpf
#
# See the file "license.txt", included in this
# distribution, for details about the copyright.

## A better stdlib would offer this...

import std / hashes
when defined(nimony):
  {.feature: "lenientnils".}

type
  pchar* = ptr UncheckedArray[char]
  StringView* = object
    p*: pchar
    len*: int

template `[]`*(s: StringView; i: int): char = s.p[i]

when not defined(nimony):
  {.pragma: untyped.}

when not defined(nimony):
  when not declared(readRawData):
    func readRawData*(s: string): ptr UncheckedArray[char] {.inline.} =
      if s.len == 0:
        nil
      else:
        cast[ptr UncheckedArray[char]](addr(s[0]))

  when not declared(beginStore):
    proc beginStore*(s: var string; newLen: int; start = 0): ptr UncheckedArray[char] {.inline.} =
      s.setLen(newLen)
      if s.len == 0:
        nil
      else:
        cast[ptr UncheckedArray[char]](addr(s[start]))

  when not declared(endStore):
    proc endStore*(s: var string) {.inline.} =
      discard

func `==`*(a, b: StringView): bool =
  if a.len == b.len:
    if a.len == 0: true
    else: cmpMem(a.p, b.p, a.len) == 0
  else:
    false

func `==`*(a: StringView; b: string): bool =
  if a.len == b.len:
    if a.len == 0: true
    else: cmpMem(a.p, b.readRawData, a.len) == 0
  else:
    false

func startsWith*(s: StringView; prefix: string): bool =
  let prefixLen = prefix.len
  let sLen = s.len
  var i = 0
  while true:
    if i >= prefixLen: return true
    if i >= sLen or s[i] != prefix[i]: return false
    inc(i)
  return false

func add*(s: var string; b: StringView) =
  let l = s.len
  s.setLen l + b.len
  for i in 0..<b.len:
    s[l+i] = b[i]

func `$`*(s: StringView): string =
  result = newString(s.len)
  if s.len > 0:
    copyMem beginStore(result, s.len, 0), s.p, s.len
    endStore(result)

func toStringViewUnsafe*(s: string): StringView =
  ## Watch out that the string lives longer than the string view!
  if s.len != 0:
    result = StringView(p: cast[pchar](s.readRawData), len: s.len)
  else:
    result = StringView(p: nil, len: 0)

func hash*(a: StringView): Hash {.inline.} =
  when defined(nimony):
    var h: Hash = 0'u
    for i in 0 ..< a.len:
      h = h !& uint(a.p[i])
    result = !$h
  else:
    hash toOpenArray(a.p, 0, a.len-1)
