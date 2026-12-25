namespace FlatBuffersCodeCert.BugInjection.Historical.H7

/-- `W7` (`PR #7440`/`#7957`/`#9196` class):
    Clause 1 (size-prefix OOB): `bufLen = 24`, `sizePrefixed = true`, `prefixVal = 4096` (`4096 + 4 > 24`).
    Clause 2 (sub-min-size): `bufLen = 10 < 12`, `sizePrefixed = false`, `rootOff = 4`. -/
def h7BufLenPrefix : Nat := 24
def h7PrefixVal : Nat := 4096
def h7RootOffPrefix : Nat := 8

def h7BufLenShort : Nat := 10
def h7RootOffShort : Nat := 4

end FlatBuffersCodeCert.BugInjection.Historical.H7
