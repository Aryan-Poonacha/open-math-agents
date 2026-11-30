#!/usr/bin/env python3
"""Length of a Lean proof for the shortest-proof rule: the characters of the file once comments (-- and /- -/, nested)
and all whitespace are removed; string literals are kept as they are. A proof replaces the one on main only if it is
at least 5% shorter and at least 20 characters shorter, so reformatting or renaming a variable is not enough.
Usage: prooflen.py FILE            -> prints the length
       prooflen.py OLD NEW         -> prints "shorter|not_shorter NEW_LEN OLD_LEN" """
import re, sys

MIN_RATIO, MIN_CHARS = 0.95, 20

CODE_MARKER = re.compile(r'/-|--|"')
COMMENT_MARKER = re.compile(r'/-|-/')

def strip(src: str, *, keep_whitespace: bool = False) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        match = (COMMENT_MARKER if depth else CODE_MARKER).search(src, i)
        if not depth:
            out.append(src[i:match.start()] if match else src[i:])
        if not match:
            break
        marker, i = match.group(), match.end()
        if marker == "/-":
            depth += 1
        elif marker == "-/":
            depth -= 1
        elif marker == "--":
            j = src.find("\n", i); i = n if j < 0 else j
        else:  # quoted string: comment markers are literal
            j = i
            while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
            out.append(src[match.start():j + 1]); i = j + 1
    code = "".join(out)
    return code if keep_whitespace else re.sub(r"\s+", "", code)

def length(path: str) -> int:
    return len(strip(open(path, encoding="utf-8", errors="replace").read()))

def shorter(old: int, new: int) -> bool:
    return new <= old * MIN_RATIO and old - new >= MIN_CHARS

if __name__ == "__main__":
    if len(sys.argv) == 3:
        o, n = length(sys.argv[1]), length(sys.argv[2])
        print(("shorter" if shorter(o, n) else "not_shorter"), n, o)
    else:
        print(length(sys.argv[1]))
