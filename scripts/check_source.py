#!/usr/bin/env python3
"""Supplementary source gate; not a replacement for Lean or semantic comparison."""
from __future__ import annotations
import argparse
import json
import pathlib
import re
import sys

FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide)\b|debug\.skipKernelTC')

def mask_comments_and_strings(source: str) -> str:
    """Mask nested Lean block comments, line comments and escaped strings."""
    chars = list(source)
    i, depth = 0, 0
    def hide(j: int) -> None:
        if chars[j] != '\n':
            chars[j] = ' '
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                hide(i); hide(i + 1); i += 2; depth += 1
            elif source.startswith('-/', i):
                hide(i); hide(i + 1); i += 2; depth -= 1
            else:
                hide(i); i += 1
        elif source.startswith('/-', i):
            hide(i); hide(i + 1); i += 2; depth = 1
        elif source.startswith('--', i):
            while i < len(source) and source[i] != '\n':
                hide(i); i += 1
        elif source[i] == '"':
            hide(i); i += 1
            while i < len(source):
                char = source[i]
                hide(i); i += 1
                if char == '\\' and i < len(source):
                    hide(i); i += 1
                elif char == '"':
                    break
        else:
            i += 1
    if depth:
        raise ValueError('unterminated block comment')
    return ''.join(chars)

def check(root: pathlib.Path) -> dict:
    files = sorted((root / 'RequestProject').rglob('*.lean'))
    if not files:
        raise ValueError('no project proof sources found')
    findings = []
    for path in files:
        code = mask_comments_and_strings(path.read_text())
        for match in FORBIDDEN.finditer(code):
            findings.append({'path': str(path.relative_to(root)),
                             'line': code.count('\n', 0, match.start()) + 1,
                             'token': match.group()})
    return {'gate': 'source_scan', 'files_scanned': len(files),
            'passed': not findings, 'findings': findings,
            'limitation': 'Static token scan only; build and axiom audit are separate gates.'}

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    result = check(args.root)
    print(json.dumps(result, indent=2))
    return 0 if result['passed'] else 1

if __name__ == '__main__':
    sys.exit(main())
