#!/usr/bin/env python3
"""Fresh kernel/axiom audit of actual nonarchimedean determinant-lattice work."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess

HERE=Path(__file__).resolve().parent
SCOPED=HERE.parent.parent
PROJECT=SCOPED.parent.parent
MODULES=('ActualTensorHullDeterminant','ActualTensorIntegralLattice','ActualSelectedFactorStructure')
ALLOWED={'propext','Classical.choice','Quot.sound'}


def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def uncomment(s): return re.sub(r'/-.*?-/', '', s, flags=re.S)

def declarations(s):
    stack=[]
    result=[]
    for line in uncomment(s).splitlines():
        m=re.match(r'^(namespace|section)\s+(\S+)',line)
        if m:
            stack.append((m[1],m[2]));continue
        m=re.match(r'^end\s+(\S+)',line)
        if m:
            if not stack or stack[-1][1]!=m[1]:raise RuntimeError('End mismatch: '+line)
            stack.pop();continue
        m=re.match(r'^(?:@\[[^]]*\]\s*)?(?:noncomputable\s+)?(?:local\s+)?'
                   r'(?:def|abbrev|theorem|lemma|structure|class|instance)\s+([\w\'.]+)',line)
        if m:
            result.append('.'.join([x[1] for x in stack if x[0]=='namespace']+[m[1]]))
    return result

def run(name,env,audit=False):
    source=HERE/(name+'.lean');log=HERE/(name+'.log')
    cmd=['lake','env','lean','--root='+str(HERE),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(source)]
    if not audit: cmd+=['-o',str(HERE/(name+'.olean'))]
    with log.open('w') as f:r=subprocess.run(cmd,cwd=PROJECT,env=env,stdout=f,stderr=subprocess.STDOUT)
    output=log.read_text()
    if r.returncode or 'declaration uses' in output or 'error:' in output:
        raise RuntimeError(name+' failed: '+str(log)+'\n'+output)
    return {'module':name,'source_sha256':sha(source),'returncode':r.returncode,'log':str(log.relative_to(PROJECT))}

def main():
    env=os.environ.copy();env['LEAN_NUM_THREADS']='2'
    env['LEAN_PATH']=str(HERE)+':'+str(SCOPED)
    env['XDG_CACHE_HOME']=str(PROJECT/'.cache-home')
    records=[];audited=[]
    for module in MODULES:
        source=uncomment((HERE/(module+'.lean')).read_text())
        if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b',source,re.M):
            raise RuntimeError('Placeholder/unproved declaration in '+module)
        for dep in re.findall(r'^import\s+(\S+)',source,re.M):
            if not (dep in MODULES or dep.startswith('Mathlib') or dep=='Iut.Concrete.LocalConstruct.Hull'):
                raise RuntimeError('Undeclared dependency '+dep)
        records.append(run(module,env));audited+=declarations((HERE/(module+'.lean')).read_text())
        print('PASS '+module,flush=True)
    (HERE/'ArithmeticCombinedAudit.lean').write_text('\n'.join('import '+m for m in MODULES)+'\n\n'+
        '\n'.join('#print axioms '+n for n in audited)+'\n')
    audit=run('ArithmeticCombinedAudit',env,audit=True)
    output=(HERE/'ArithmeticCombinedAudit.log').read_text()
    found=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output,re.S)
    bad=[a.strip() for ax in found for a in ax.split(',') if a.strip() not in ALLOWED]
    if bad:raise RuntimeError('Unexpected axioms: '+repr(bad))
    count=len(re.findall(r'depends on axioms:|does not depend on any axioms',output))
    if count!=len(audited):raise RuntimeError(f'Count mismatch {count}!={len(audited)}')
    sources=['Iut/Concrete/LocalConstruct/'+s+'.lean' for s in ('Packet','Integral','MaximalOrder','Hull')]
    sources+=['lean-toolchain','lake-manifest.json']
    result={'scope':'Actual finite nonarchimedean tensor determinants, selected native field/integer structure, relative determinant fractional ideal normalized by actual structure-sheaf determinant; no global marked cQ3 realization or Cor3.12',
            'verified_at':datetime.now(timezone.utc).isoformat(),'records':records,'audit':audit,
            'audited_declarations':count,'declarations':audited,'allowed_axioms':sorted(ALLOWED),
            'source_bindings':[{'path':p,'sha256':sha(PROJECT/p)} for p in sources]}
    (HERE/'arithmetic-verification-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(f'PASS {count} actual arithmetic declarations; standard axioms only',flush=True)

if __name__=='__main__':main()
