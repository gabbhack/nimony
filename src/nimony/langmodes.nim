#       Nimony
# (c) Copyright 2025 Andreas Rumpf
#
# See the file "license.txt", included in this
# distribution, for details about the copyright.

## Language modes ("check X:on|off") for Nimony.

type
  CheckMode* = enum
    BoundCheck
    RangeCheck
    EvalEnumCheck  ## Checked enum conversions in the const evaluator.

  ModuleFlag* = enum
    IsSystem, IsMain, SkipSystem

const
  DefaultSettings* = {BoundCheck, RangeCheck}

const
  shortcuts: array[CheckMode, char] = [
    BoundCheck: 'b',
    RangeCheck: 'r',
    EvalEnumCheck: 'e'
  ]

func genFlags*(s: set[CheckMode]): string =
  result = ""
  for e in s:
    result.add shortcuts[e]

func parseFlags*(s: string): set[CheckMode] =
  result = {}
  var i = 0
  while i < s.len:
    let c = s[i]
    for m in low(CheckMode) .. high(CheckMode):
      if c == shortcuts[m]:
        result.incl m
        break
    inc i
