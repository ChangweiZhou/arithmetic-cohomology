#!/usr/bin/env python3
"""Find theorems whose proofs use section variables that Lean 4 will not include.

Lean 4 includes a section variable in a theorem only if it is mentioned in the
statement (or binders), is a dependency of an included variable's type, is an
instance-implicit whose type only mentions included variables, or is named by an
`include`. Proof-only uses are errors. This scanner approximates that rule.

usage: include_scan.py [--fix] FILE...
  prints  FILE:LINE  theorem  missing=[v1 v2 ...]
  --fix inserts `include v1 v2 in` before each flagged declaration.
"""
import re, sys

KW = r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example|opaque|axiom)'
DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*' + KW + r'\b')
IDENT = re.compile(r"[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏𝓞ℓ][A-Za-z0-9_'Ͱ-Ͽἀ-῿₀-ₜ℀-⅏₀-₉!?]*")


def strip_comments(s):
    # remove block comments (nesting) except keep line structure; remove line comments
    out, i, depth, n = [], 0, 0, len(s)
    while i < n:
        if s.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and s.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if s[i] == '"':  # string literal
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append(s[i:j + 1]); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def split_commands(lines):
    """Yield (start_line_idx, end_line_idx_exclusive) of top-level commands."""
    starts = [i for i, l in enumerate(lines) if l and not l[0].isspace() and l.strip()]
    for k, a in enumerate(starts):
        b = starts[k + 1] if k + 1 < len(starts) else len(lines)
        yield a, b


def parse_binders(text):
    """Return list of (name, kind, type_text) from a binder string like (a b : T) {c : U} [inst : V]."""
    res, i, n = [], 0, len(text)
    pairs = {'(': ')', '{': '}', '[': ']', '⦃': '⦄', '⟨': '⟩'}
    while i < n:
        c = text[i]
        if c in '({[⦃':
            close, depth, j = pairs[c], 1, i + 1
            while j < n and depth:
                if text[j] in pairs and text[j] != '⟨': depth += 1
                elif text[j] in ')}]⦄': depth -= 1
                j += 1
            inner = text[i + 1:j - 1]
            kind = {'(': 'explicit', '{': 'implicit', '[': 'inst', '⦃': 'strict'}[c]
            if ':' in inner and not inner.lstrip().startswith(':'):
                # split at first top-level ':'
                d, k = 0, 0
                for k, ch in enumerate(inner):
                    if ch in '([{⦃': d += 1
                    elif ch in ')]}⦄': d -= 1
                    elif ch == ':' and d == 0 and not inner[k:k + 2] == ':=':
                        break
                names, ty = inner[:k], inner[k + 1:]
                for nm in names.split():
                    res.append((nm, kind, ty))
            elif kind == 'inst':
                res.append(('_inst', kind, inner))
            i = j
        else:
            i += 1
    return res


def idents(text):
    return set(IDENT.findall(text))


class Scope:
    def __init__(self, parent=None):
        self.vars = []          # (name, kind, type)
        self.notations = []     # (tokens, body)
        self.includes = set()
        self.parent = parent

    def all_vars(self):
        out = self.parent.all_vars() if self.parent else []
        return out + self.vars

    def all_notations(self):
        out = self.parent.all_notations() if self.parent else []
        return out + self.notations

    def all_includes(self):
        out = set(self.parent.all_includes()) if self.parent else set()
        return out | self.includes


NOTATION_RE = re.compile(r'^(?:local\s+|scoped\s+)?notation(?::\d+)?\s+(.*?)=>(.*)$', re.S)


def notation_tokens(lhs):
    return re.findall(r'"([^"]+)"', lhs)


def expand_mentions(text, notations, depth=0):
    """identifiers in text plus identifiers in bodies of notations whose leading token occurs."""
    ids = idents(text)
    if depth > 6:
        return ids
    for toks, body in notations:
        if toks and toks[0] in text:
            # cheap containment test on the leading token
            t = toks[0]
            if re.search(r'(?<![\w])' + re.escape(t) if t[0].isalnum() else re.escape(t), text):
                ids |= expand_mentions(body, notations, depth + 1)
    return ids


def split_stmt_proof(cmd):
    """Return (stmt, proof) split at the declaration's top-level :=, skipping letI/let/have lines."""
    d, i, n = 0, 0, len(cmd)
    while i < n:
        ch = cmd[i]
        if ch in '([{⦃⟨': d += 1
        elif ch in ')]}⦄⟩': d -= 1
        elif cmd.startswith(':=', i) and d == 0:
            ls = cmd.rfind('\n', 0, i) + 1
            head = cmd[ls:i].strip()
            if not re.match(r'(letI|haveI|let|have|set)\b', head) and not re.search(r'\b(letI|haveI|let|have)\b[^\n]*$', cmd[ls:i]):
                return cmd[:i], cmd[i + 2:]
        elif cmd.startswith('|', i) and d == 0 and i > 0 and cmd[i - 1] == '\n':
            return cmd[:i], cmd[i:]
        i += 1
    return cmd, ''


def scan(path, fix=False):
    raw = open(path).read()
    s = strip_comments(raw)
    lines = s.split('\n')
    rawlines = raw.split('\n')
    scope = Scope()
    findings = []
    pending_include = set()
    for a, b in split_commands(lines):
        cmd = '\n'.join(lines[a:b])
        head = lines[a].strip()
        if re.match(r'(section|namespace)\b', head):
            scope = Scope(scope)
            continue
        if re.match(r'end\b', head):
            if scope.parent: scope = scope.parent
            continue
        if re.match(r'variable\b', head):
            scope.vars += parse_binders(cmd[len('variable'):])
            continue
        m = re.match(r'include\s+(.*?)(\s+in)?\s*$', cmd.strip(), re.S)
        if head.startswith('include'):
            mm = re.match(r'include\s+(.+?)\s+in\b(.*)', cmd, re.S)
            if mm:
                pending_include |= set(mm.group(1).split())
                rest = mm.group(2).strip()
                if not rest:
                    continue
                cmd = rest
                head = cmd.split('\n')[0].strip()
            else:
                scope.includes |= set(cmd.split()[1:])
                continue
        while head.startswith('omit'):
            mm = re.match(r'omit\s+.+?\s+in\b(.*)', cmd, re.S)
            if not mm: break
            cmd = mm.group(1).strip(); head = cmd.split('\n')[0].strip()
        mn = NOTATION_RE.match(cmd.strip())
        if mn and 'notation' in head.split()[0:3]:
            scope.notations.append((notation_tokens(mn.group(1)), mn.group(2)))
            continue
        if not DECL_RE.match(head):
            pending_include = set()
            continue
        if not re.search(r'\b(theorem|lemma)\b', head.split(':')[0] + ' ' + head):
            pending_include = set()
            continue
        mname = re.search(r'\b(?:theorem|lemma)\s+(\S+)', cmd)
        name = mname.group(1) if mname else '?'
        stmt, proof = split_stmt_proof(cmd)
        vars_ = scope.all_vars()
        nots = scope.all_notations()
        vnames = [v[0] for v in vars_ if v[0] != '_inst']
        mentioned = expand_mentions(stmt, nots)
        included = {v for v in vnames if v in mentioned} | scope.all_includes() | pending_include
        # dependency closure through types
        changed = True
        while changed:
            changed = False
            for nm, kind, ty in vars_:
                if nm in included:
                    deps = expand_mentions(ty, nots)
                    for v in vnames:
                        if v in deps and v not in included:
                            included.add(v); changed = True
        used = expand_mentions(proof, nots)
        # local binders introduced in the declaration's own signature shadow section vars
        own = set()
        sig = stmt.split(':', 1)[0] if ':' in stmt else stmt
        for nm, _, _ in parse_binders(stmt[len(name) + stmt.find(name):] if name in stmt else stmt):
            own.add(nm)
        missing = []
        for nm, kind, ty in vars_:
            if nm == '_inst' or kind == 'inst' or nm in included or nm in own:
                continue
            if nm not in used:
                continue
            # only Prop-like hypotheses / data vars with distinctive names (avoid local shadowing)
            if len(nm) <= 1:
                continue
            # crude shadowing check: name re-bound in proof via fun/intro/obtain/rcases/let/have
            if re.search(r'(fun|intro|intros|obtain|rcases|rintro|with|let|have|set)\b[^\n]*\b' + re.escape(nm) + r'\b', proof):
                continue
            missing.append(nm)
        if missing:
            findings.append((a, name, missing))
        pending_include = set()
    if fix and findings:
        out = rawlines[:]
        for a, name, missing in sorted(findings, reverse=True):
            # walk back over docstring / attributes / omit lines to command start
            i = a
            while i > 0 and (rawlines[i - 1].strip().startswith(('@[', 'omit', 'set_option')) or rawlines[i - 1].rstrip().endswith('-/')):
                if rawlines[i - 1].rstrip().endswith('-/'):
                    j = i - 1
                    while j >= 0 and '/--' not in rawlines[j] and '/-' not in rawlines[j]:
                        j -= 1
                    i = j
                else:
                    i -= 1
            # skip if include already directly present
            if i > 0 and rawlines[i - 1].startswith('include '):
                continue
            out.insert(i, 'include ' + ' '.join(missing) + ' in')
        open(path, 'w').write('\n'.join(out))
    return findings


if __name__ == '__main__':
    args = sys.argv[1:]
    fix = '--fix' in args
    files = [x for x in args if x != '--fix']
    tot = 0
    for f in files:
        for a, name, missing in scan(f, fix):
            tot += 1
            print(f'{f}:{a + 1}  {name}  missing={missing}')
    print('total', tot, file=sys.stderr)
