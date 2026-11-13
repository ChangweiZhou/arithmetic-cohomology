"""Replace σ-dependent local instances (Algebra K ℂ, Algebra (𝓞 K) ℂ,
IsScalarTower (𝓞 K) K ℂ) by explicit letI in every declaration statement and body,
the convention used by the accepted owners. Usage: python3 letisigma.py FILE..."""
import re, sys
PATS = [r"local instance\s*:\s*Algebra K ℂ\s*:=\s*σ\.toAlgebra\s*\n",
        r"local instance\s*:\s*Algebra \(𝓞 K\) ℂ\s*:=\s*\(σ\.comp \(algebraMap \(𝓞 K\) K\)\)\.toAlgebra\s*\n",
        r"local instance\s*:\s*IsScalarTower \(𝓞 K\) K ℂ\s*:=\s*IsScalarTower\.of_algebraMap_eq \(fun _ => rfl\)\s*\n"]
LETS = ["letI : Algebra K ℂ := σ.toAlgebra",
        "letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra",
        "letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)"]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*(?:theorem|lemma|def|abbrev|instance)\b", re.M)
def depth_scan(s, i, stop):
    d = 0
    while i < len(s):
        c = s[i]
        if c in "([{⟨": d += 1
        elif c in ")]}⟩": d -= 1
        elif d == 0:
            for t in stop:
                if s.startswith(t, i): return i, t
        i += 1
    return -1, None
def conv(s):
    found = [p for p in PATS if re.search(p, s)]
    if not found: return s, 0
    n = len(found)
    for p in PATS: s = re.sub(p, "", s)
    s = re.sub(r'local notation "J" => (primeHorizontalPointIndex K\s*\([^\n]*\))',
               r'local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra\n  \1)', s)
    lets = LETS[:3]
    out = []; pos = 0; cnt = 0
    for m in DECL.finditer(s):
        if m.start() < pos: continue
        # find signature colon then :=
        i, t = depth_scan(s, m.end(), [" :=", ":=", " where", "\n\n"])
        if t is None or t in (" where", "\n\n"): continue
        j, t2 = depth_scan(s, m.end(), [" : ", " :\n"])
        out.append(s[pos:m.start()])
        if j != -1 and j < i:
            hdr = s[m.start():j + len(t2)]
            ty = s[j + len(t2):i]
            ind = "\n    "
            hdr = hdr.rstrip()
            out.append(hdr + ind + ind.join(lets) + ind + ty.lstrip())
        else:
            out.append(s[m.start():i])
        # body
        rest = s[i:]
        mb = re.match(r"\s*:=\s*by\b", rest)
        if mb:
            out.append(rest[:mb.end()] + "\n  " + "\n  ".join(lets))
            pos = i + mb.end()
        else:
            mb = re.match(r"\s*:=", rest)
            out.append(rest[:mb.end()] + "\n  " + "\n  ".join(lets) + "\n ")
            pos = i + mb.end()
        cnt += 1
    out.append(s[pos:])
    return "".join(out), cnt
if __name__ == "__main__":
  for f in sys.argv[1:]:
    s = open(f).read()
    t, c = conv(s)
    if c:
        open(f, "w").write(t); print(f, c, "decls")
