import re
TOP=re.compile(r'^(?:@\[|/--|(?:private |protected |noncomputable |partial |unsafe )*(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|example)\b|section\b|namespace\b|end\b|variable\b|open\b|#|attribute\b|set_option\b|local\b|include\b|omit\b|universe\b|/-)',re.M)
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)(def|theorem|lemma|abbrev|structure|class|inductive|opaque|instance) +([^\s(:{\[]+)')
def parse(p):
    lines=open(p).read().split('\n'); stack=[]; items=[]; i=0
    while i<len(lines):
        l=lines[i]
        m=re.match(r'^namespace (\S+)',l)
        if m: stack.append(m.group(1).split('.')); i+=1; continue
        if re.match(r'^section(?: \S+)?\s*$',l): stack.append([]); i+=1; continue
        if re.match(r'^end(?: \S+)?\s*$',l):
            if stack: stack.pop()
            i+=1; continue
        ns=[x for v in stack for x in v]
        start=i; j=i
        if l.startswith('/--'):
            while j<len(lines) and '-/' not in lines[j]: j+=1
            j+=1
        while j<len(lines) and lines[j].startswith('@[') and not dre.match(lines[j]): j+=1
        if j<len(lines):
            m=dre.match(lines[j])
            if m and 'private' not in m.group(1):
                k=j+1
                while k<len(lines) and not (lines[k] and not lines[k][0].isspace() and TOP.match(lines[k])): k+=1
                items.append(('.'.join(ns+[m.group(3)]),start,k,'\n'.join(lines[j:k]).strip()))
                i=k; continue
        i+=1
    return lines,items
