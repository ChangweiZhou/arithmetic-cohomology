#!/usr/bin/env python3
"""Execute the frozen four-chunk norm constructor; no incomplete seed is stress."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd, prod, log
import hashlib, importlib.util, json, random, signal, time
import sympy as S

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'docs/Parshin/sources/exact_norm_campaign_20261011'
spec=importlib.util.spec_from_file_location('norm_design',OUT/'design_generator.py')
G=importlib.util.module_from_spec(spec); spec.loader.exec_module(G)
config=json.loads((OUT/'design_manifest.json').read_text())
G.validate_design(OUT/'design_manifest.json')
rng=random.Random(20261011)

def factor_timeout(signum,frame): raise TimeoutError('factor budget exhausted')
signal.signal(signal.SIGALRM,factor_timeout)

def factor_source(A,b):
    blocks={}
    signal.alarm(config['finite_budgets']['factorization_wall_seconds_per_seed'])
    try:
        for n in [A,b,A*A+b*b,A*A+9*b*b]:
            for p,e in S.factorint(n).items():
                assert S.isprime(p)
                blocks[int(p)]=blocks.get(int(p),0)+int(e)
    finally: signal.alarm(0)
    T=A*b*(A*A+b*b)*(A*A+9*b*b)
    assert prod(p**e for p,e in blocks.items())==T
    return sorted(blocks.items())

def prime_chunk(center,character,T,used,mod4=False):
    p=int(S.nextprime(max(4,center-1)))
    for _ in range(10000):
        if p not in used and gcd(p,6*T)==1 and (not mod4 or p%4==1) and pow(character%p,(p-1)//2,p)==1:
            assert S.isprime(p)
            return p
        p=int(S.nextprime(p))
    raise ValueError('chunk prime budget exhausted')

def audit(seed):
    A,b=seed['A'],seed['b']; UC,UD,UE,UF=seed['U_chunks']
    r0,qalpha=G.sixth_parts(A,b); s0=qalpha//12; T0=2*s0
    ds=G.block_divisors(seed['T0_factor_blocks'],T0,config['finite_budgets']['materialized_divisors_per_seed'])
    stat=dict(pairs=0,divisor_product_pass=0,E_power_pass=0,both_power_pass=0,allocation_identity_pass=0,fourth_power_tests=0,fourth_power_pass=0)
    if ds is None: return stat
    for C0,D0 in G.diagonal_pairs(ds):
        if stat['pairs']==config['finite_budgets']['allocations_per_seed']: break
        stat['pairs']+=1
        if T0%(C0*D0): continue
        stat['divisor_product_pass']+=1
        C,D=C0*UC**4,D0*UD**4; E,F=C*C+D*D,C*C+9*D*D
        if E%UE**4: continue
        stat['E_power_pass']+=1
        if F%UF**4: continue
        stat['both_power_pass']+=1
        if C0*D0*(E//UE**4)*(F//UF**4)!=T0: continue
        stat['allocation_identity_pass']+=1
        pre,anti=G.sixth_parts(C,D)
        assert anti==qalpha*prod(seed['U_chunks'])**4
        stat['fourth_power_tests']+=1
        n=r0*prod(seed['U_chunks'])**4-pre
        if n>0 and n%s0==0 and G.fourth_root(n//s0) is not None: stat['fourth_power_pass']+=1
    return stat

rows=[]; summaries=[]
scales=[dict(cap=512,A_low=1,A_high=32),dict(cap=1024,A_low=128,A_high=256),dict(cap=2048,A_low=4096,A_high=4352)]
for scale_index,scale in enumerate(scales):
    sources=[]; used_sources=set()
    if scale_index==0: sources.extend([(1,9),(1,10)]); used_sources.update(sources)
    while len(sources)<config['finite_budgets']['source_seeds_per_scale']:
        A=rng.randint(scale['A_low'],scale['A_high']); b=rng.randint(9*A,10*A)
        if gcd(A,b)==1 and (A,b) not in used_sources: sources.append((A,b)); used_sources.add((A,b))
    start=len(rows)
    for index,(A,b) in enumerate(sources):
        begin=time.monotonic(); row=dict(scale_index=scale_index,coefficient_bit_cap=scale['cap'],source_index=index,A=A,b=b)
        try:
            r0,qalpha=G.sixth_parts(A,b); s0=qalpha//12; common=gcd(r0,s0); s=s0//common; T0=2*s0
            assert 54%common==0 and r0*r0-432*s0*s0==(A*A-3*b*b)**6
            planning=config['planned_pressure'][index%len(config['planned_pressure'])]
            exponent=Q(planning['minimum_log_U_over_log_s'])
            center=int(S.integer_nthroot(s**exponent.numerator,6*exponent.denominator)[0])
            chars=[-3*s0,-s0,s0,-3*s0]; chunks=[]
            for j,char in enumerate(chars):
                target=center if j<2 else center*center
                chunks.append(prime_chunk(target+rng.randint(0,8),char,T0*abs(A*A-3*b*b),set(chunks),j>=2))
            assert gcd(prod(chunks),A*A-3*b*b)==1
            factors=factor_source(A,b)
            seed=dict(A=A,b=b,U_chunks=chunks,T0_factor_blocks=factors,coefficient_bit_cap=scale['cap'])
            result=G.construct(seed,config['finite_budgets']['allocations_per_seed'],config['finite_budgets']['materialized_divisors_per_seed'],scale['cap'])
            bound=max(17*s,abs(r0//common)+s)*prod(chunks)**4
            assert bound.bit_length()<=scale['cap']
            row['sufficient_output_coefficient_bound_bits']=bound.bit_length()
            stats=audit(seed)
            assert stats['pairs']==result['pairs_inspected']
            row.update(seed=seed,T0=T0,r0=r0,s0=s0,r=r0//common,s=s,normalization_factor=common,planning_ratio_ceiling=planning['ratio_ceiling'],planning_log_U_over_log_s=log(prod(chunks))/log(s),divisor_count=prod(e+1 for p,e in factors),allocation_status=result['status'],stages=stats,algebraic_seeds=result['seeds'],certified_full_ratio=None,stress_admitted=False,complete_ledger=False)
        except (TimeoutError,ValueError) as e:
            row.update(allocation_status='feasibility_or_factorization_failure',reason=str(e),algebraic_seeds=[],certified_full_ratio=None,stress_admitted=False,complete_ledger=False)
        row['elapsed_seconds']=round(time.monotonic()-begin,6); rows.append(row)
        if (index+1)%32==0: print('scale',scale_index,'sources',index+1,'algebraic seeds',sum(len(r['algebraic_seeds']) for r in rows[start:]),flush=True)
    cohort=rows[start:]
    summaries.append(dict(scale=scale,source_seeds=len(cohort),pairs_inspected=sum(r.get('stages',{}).get('pairs',0) for r in cohort),algebraic_seeds=sum(len(r['algebraic_seeds']) for r in cohort),allocation_budget_exhausted=sum(r['allocation_status']=='allocation_budget_exhausted' for r in cohort),finished_allocations=sum(r['allocation_status']=='finite_allocations_finished' for r in cohort),E_power_pass=sum(r.get('stages',{}).get('E_power_pass',0) for r in cohort),both_power_pass=sum(r.get('stages',{}).get('both_power_pass',0) for r in cohort),allocation_identity_pass=sum(r.get('stages',{}).get('allocation_identity_pass',0) for r in cohort),fourth_power_pass=sum(r.get('stages',{}).get('fourth_power_pass',0) for r in cohort),complete_ledgers=0,admitted_stress=0))
    (OUT/'results.json').write_text(json.dumps(dict(seed=20261011,scales=summaries,rows=rows,adequate_stress=False,scope='Declared finite allocations only; no completeness beyond budgets or source/chunk coverage'),indent=2)+'\n')
print(json.dumps(summaries,indent=2)); print('Adequate stress: false; complete stable/field/metric ledgers: 0')
