import re,subprocess
files=subprocess.check_output(['git','diff','--name-only','8a8b9b87','--','RequestProject','rr']).decode().split()
MOD=re.compile(r'^(variable|include|omit|set_option) .* in\s*$')
DEC=re.compile(r'^\s*(?:@\[|/--|(?:private |protected |noncomputable |partial |unsafe |scoped |local )*(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|example|irreducible_def|alias|notation|macro|syntax|elab|attribute)\b)')
for f in files:
    if not f.endswith('.lean'): continue
    try: L=open(f).read().split('\n')
    except FileNotFoundError: continue
    orig=list(L)
    while True:
        out=[];ch=False
        for i,l in enumerate(L):
            if MOD.match(l):
                j=i+1
                while j<len(L) and L[j].strip()=='': j+=1
                nxt=L[j] if j<len(L) else ''
                if not (DEC.match(nxt) or (MOD.match(nxt) and nxt.strip()!=l.strip())):
                    ch=True; continue
            out.append(l)
        L=out
        if not ch: break
    if L!=orig: open(f,'w').write('\n'.join(L)); print('fixed',f)
