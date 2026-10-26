"""Summarize failing modules of a lake build log: module, first errors."""
import re,sys
log=open(sys.argv[1]).read().split('\n')
out=[]; i=0
while i<len(log):
    m=re.match(r'^✖ \[\d+/\d+\] Building (\S+)',log[i])
    if m:
        mod=m.group(1); errs=[]; j=i+1
        while j<len(log) and not re.match(r'^[✔✖⚠] \[',log[j]):
            if log[j].startswith('error:'): errs.append(log[j][:220])
            j+=1
        out.append((mod,errs)); i=j; continue
    i+=1
for mod,errs in out:
    print(f'## {mod} ({len(errs)} errors)')
    for e in errs[:4]: print('   ',e)
