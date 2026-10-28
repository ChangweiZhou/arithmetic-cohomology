#!/usr/bin/env python3
"""Replace the proofs of theorems/lemmas in a Lean source prefix by `sorry`.

Used to make diagnostic compiles check only the declaration under study:
definitions, instances, notations, variables etc. are kept verbatim (their
bodies may be unfolded later), only theorem/lemma proofs become `sorry`.
Never use this on files that are committed; it is for scratch copies only.

usage as a script: sorry_prefix.py IN OUT   (whole file)
"""
import re, sys

THM = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\b')


def _split(cmd):
    """index of the declaration's top-level := (skipping letI/have/let lines), or -1."""
    d, i, n = 0, 0, len(cmd)
    while i < n:
        ch = cmd[i]
        if cmd.startswith('--', i):
            j = cmd.find('\n', i); i = n if j < 0 else j; continue
        if cmd.startswith('/-', i):
            j = cmd.find('-/', i); i = n if j < 0 else j + 2; continue
        if ch in '([{⦃⟨': d += 1
        elif ch in ')]}⦄⟩': d -= 1
        elif cmd.startswith(':=', i) and d == 0:
            ls = cmd.rfind('\n', 0, i) + 1
            line = cmd[ls:i]
            if not re.search(r'\b(letI|haveI|let|have|set)\b', line):
                return i
        i += 1
    return -1


def sorry_proofs(text):
    lines = text.split('\n')
    starts = [k for k, l in enumerate(lines) if l and not l[0].isspace()]
    starts.append(len(lines))
    out, prev = [], 0
    for idx in range(len(starts) - 1):
        a, b = starts[idx], starts[idx + 1]
        out.extend(lines[prev:a])
        block = '\n'.join(lines[a:b])
        head = lines[a]
        # look through `include ... in` / `omit ... in` prefixes
        core = re.sub(r'^(?:(?:include|omit)\s+[^\n]*?\s+in\s+)+', '', block)
        if THM.match(core.lstrip()):
            k = _split(block)
            if k >= 0:
                block = block[:k] + ':= by\n  sorry\n'
        out.append(block)
        prev = b
    out.extend(lines[prev:])
    return '\n'.join(out)


if __name__ == '__main__':
    open(sys.argv[2], 'w').write(sorry_proofs(open(sys.argv[1]).read()))
