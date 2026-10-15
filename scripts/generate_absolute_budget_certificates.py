#!/usr/bin/env python3
"""Generate exact Lucas prime proofs and arithmetic rows. No computed primality
is trusted: complete factor lists and binary modular-residue proofs are checked
by Lean. Uncertified source cofactors receive no primality assertion.
"""
from pathlib import Path
import json,math,sympy as s,sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'docs/Parshin/sources/absolute_budget_corestriction_20261014/attachment'
BASE=SRC.parent
OUT=ROOT/'RequestProject/Parshin/AbsoluteBudgetCorestriction'
source=json.loads((SRC/'prime_certificates.json').read_text())['certificates']
cert={}
def prove(n):
 if n in cert:return
 if n<10000:cert[n]={'kind':'trial'};return
 fs={int(q):int(e) for q,e in s.factorint(n-1).items()}
 for q in fs:prove(q)
 for a in range(2,10000):
  if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in fs):break
 else:raise ValueError(n)
 cert[n]={'kind':'lucas','a':a,'factors':fs}
for n in map(int,source):prove(n)
(BASE/'LUCAS_CERTIFICATES.json').write_text(json.dumps({'source_primes':len(source),'total_primes':len(cert),'certificates':{str(n):cert[n] for n in sorted(cert)}},indent=2)+'\n')
header='set_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\nnamespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality\n'
def chain(n,a,e):
 if e==0:return '(by simp)'
 prev=e//2;r=pow(a,prev,n);res=pow(a,e,n)
 helper='residue_even' if e%2==0 else 'residue_odd'
 return f'({helper} {n} {a} {prev} {r} {res} {chain(n,a,prev)} (by decide +kernel))'
ns=sorted(cert);chunks=[ns[j:j+15] for j in range(0,len(ns),15)]
for j,chunk in enumerate(chunks):
 imp='FastPrimality' if j==0 else f'Primes.Part{j-1:02}'
 lines=[f'import RequestProject.Parshin.AbsoluteBudgetCorestriction.{imp}\n'+header]
 for n in chunk:
  c=cert[n]
  if c['kind']=='trial':lines.append(f'theorem prime_{n} : Nat.Prime {n} := by norm_num\n');continue
  fs=c['factors'];ps=[q for q,e in fs.items() for _ in range(e)];distinct=list(fs);a=c['a'];lst=str(ps)
  lines.append(f'theorem prime_{n} : Nat.Prime {n} := by')
  lines.append(f'  have hmain : ({a}:ZMod {n})^{n-1}=1 := {chain(n,a,n-1)}')
  for q in distinct:
   res=pow(a,(n-1)//q,n)
   lines.append(f'  have hshort{q} : ({a}:ZMod {n})^{(n-1)//q}=({res}:ZMod {n}) := {chain(n,a,(n-1)//q)}')
  lines.append(f'  apply lucas_residue_certificate {n} {a} {lst} (by decide +kernel) ?_ hmain ?_')
  lines.append('  · intro q hq\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq')
  lines.append('    rcases hq with '+' | '.join('rfl' for _ in ps))
  for q in ps:lines.append(f'    · exact prime_{q}')
  lines.append('  · intro q hq\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq')
  lines.append('    rcases hq with '+' | '.join('rfl' for _ in ps))
  for q in ps:
   lines.append(f'    · change ({a}:ZMod {n})^{(n-1)//q} ≠ 1\n      rw [hshort{q}]\n      decide +kernel')
  lines.append(f'#check prime_{n}\n')
 lines.append('end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality\n')
 p=OUT/'Primes'/f'Part{j:02}.lean';p.parent.mkdir(exist_ok=True);p.write_text('\n'.join(lines))
print('Actual prime declarations',len(ns),'of which source',len(source),'parts',len(chunks),flush=True)
rows=json.loads((SRC/'field_account_results.json').read_text())['rows']
for row in rows:
 idx=row['index'];u=int(row['u']);v=int(row['v']);delta=int(row['Delta']);bs=list(map(int,row['B_factors']));bt=abs(math.prod(bs));C=int(row['cusp_support_product']);B=int(row['certified_odd_contact_product'])
 lines=['import RequestProject.Parshin.AbsoluteBudgetCorestriction.Primes.Part09\nimport RequestProject.Parshin.AbsoluteBudgetCorestriction.CertifiedSupport\n'+header.replace('.Primality','.Rows')]
 lines.append(f'namespace Row{idx}\ndef u : ℕ := {u}\ndef v : ℕ := {v}\ndef delta : ℤ := {delta}\ndef cuspProduct : ℕ := {C}\ndef contactProduct : ℕ := {B}\n')
 lines.append(f'theorem actual_parameter : Nat.Coprime u v ∧ 0<u ∧ u%5 ≠ 0 ∧ u%19 ≠ 0 ∧ v%5=(2*u)%5 ∧ v%19=u%19 ∧ (v:ℤ)^4-432*(u:ℤ)^4=delta ∧ delta ≠ 0 := by decide +kernel\n')
 for t,val in zip([0,2,3,4],[delta]+bs):
  ff=SRC/f'factor_{u}_{v}_{t}.json'
  if ff.exists():
   f=json.loads(ff.read_text())['factors'];product='*'.join(f'{p}^{e}' for p,e in f.items())
   lines.append(f'theorem supplied_factor_product_{t} : ({abs(val)}:ℕ)={product} := by decide +kernel\n')
 for j,(val,equation) in enumerate(zip(bs,[f'13783175*(v:ℤ)^4-79509600*(v:ℤ)^2*(u:ℤ)^2-4368681216*(u:ℤ)^4',f'1649*(v:ℤ)^6+73024*(v:ℤ)^4*(u:ℤ)^2-5136048*(v:ℤ)^2*(u:ℤ)^4+60466176*(u:ℤ)^6',f'5035825*(v:ℤ)^8-314015840*(v:ℤ)^6*(u:ℤ)^2+7264941568*(v:ℤ)^4*(u:ℤ)^4-73569669120*(v:ℤ)^2*(u:ℤ)^6+279595597824*(u:ℤ)^8']),2):
  lines.append(f'theorem actual_contact_factor_{j} : {equation}=({val}:ℤ) := by decide +kernel\n')
 cuspdata=json.loads((SRC/f'factor_{u}_{v}_0.json').read_text())['factors']
 cusps=[]
 for p,exp in cuspdata.items():
  p=int(p);exp=int(exp)
  if p<5 or exp%3==0 or str(p) not in source:continue
  cusps.append(p);cof=abs(delta)//p**exp
  lines.append(f'theorem cusp_prime_{p} : Nat.Prime {p} ∧ (5:ℕ) ≤ {p} ∧ {exp}%3 ≠ (0:ℕ) ∧ ({abs(delta)}:ℕ)={p}^{exp}*{cof} ∧ {cof}%{p} ≠ (0:ℕ) := by\n  exact ⟨Primality.prime_{p},by decide +kernel⟩\n')
 contacts=[]
 for p,exp in row['certified_odd_contact_primes'].items():
  p=int(p);exp=int(exp);cof=bt//p**exp;contacts.append(p)
  lines.append(f'theorem contact_prime_{p} : Nat.Prime {p} ∧ (5:ℕ) ≤ {p} ∧ {exp}%2=(1:ℕ) ∧ ({bt}:ℕ)={p}^{exp}*{cof} ∧ {cof}%{p} ≠ (0:ℕ) ∧ ({abs(delta)}:ℕ)%{p} ≠ 0 := by\n  exact ⟨Primality.prime_{p},by decide +kernel⟩\n')
 for pp in cusps:
  ee=int(cuspdata[str(pp)]);cof=abs(delta)//pp**ee
  lines.append(f'theorem cusp_order_{pp} : padicValNat {pp} delta.natAbs={ee} :=\n  Support.exact_padic_order {pp} {ee} {cof} _ Primality.prime_{pp} (by decide +kernel) (by decide +kernel)\n')
  lines.append(f'theorem cusp_member_{pp} : {pp} ∈ Support.cuspPrimes delta.natAbs :=\n  Support.cusp_certificate_member {pp} {ee} {cof} _ Primality.prime_{pp} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n')
 for pp in contacts:
  ee=int(row['certified_odd_contact_primes'][str(pp)]);cof=bt//pp**ee
  lines.append(f'theorem contact_order_{pp} : padicValNat {pp} {bt}={ee} :=\n  Support.exact_padic_order {pp} {ee} {cof} _ Primality.prime_{pp} (by decide +kernel) (by decide +kernel)\n')
  lines.append(f'theorem contact_member_{pp} : {pp} ∈ Support.contactPrimes {bt} delta.natAbs :=\n  Support.contact_certificate_member {pp} {ee} {cof} _ _ Primality.prime_{pp} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n')
 for name,pp_list,product,target in [('cusp',cusps,'cuspProduct','Support.cuspPrimes delta.natAbs'),('contact',contacts,'contactProduct',f'Support.contactPrimes {bt} delta.natAbs')]:
  ss=f'({pp_list}:List ℕ).toFinset'
  targetValue='Support.C3 delta.natAbs' if name=='cusp' else f'Support.O2 {bt} delta.natAbs'
  args='delta.natAbs' if name=='cusp' else f'{bt} delta.natAbs'
  lines.append(f'theorem {name}_partial_log : Real.log ({product}:ℝ) ≤ {targetValue} := by\n  have hs : {ss} ⊆ {target} := by\n    intro p hp\n    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hp')
  if pp_list:
   lines.append('    rcases hp with '+' | '.join('rfl' for _ in pp_list))
   for pp in pp_list:lines.append(f'    · exact {name}_member_{pp}')
  else:lines.append('    all_goals exact hp.elim')
  lines.append(f'  have hprod : (∏ p ∈ {ss}, p)={product} := by decide +kernel\n  have hh := Support.certified_{name}_log {ss} {args} hs\n  simpa only [hprod] using hh\n')
 lines.append(f'theorem certified_field_cost (d : ℝ) (hfull : (2/3)*Support.C3 delta.natAbs+Support.O2 {bt} delta.natAbs/24 ≤ d) :\n    (2/3)*Real.log (cuspProduct:ℝ)+Real.log (contactProduct:ℝ)/24 ≤ d := by\n  have hC := cusp_partial_log\n  have hB := contact_partial_log\n  linarith\n')
 lines.append(f'theorem certified_supports : ({cusps}:List ℕ).Nodup ∧ ({contacts}:List ℕ).Nodup ∧ ({cusps}:List ℕ).prod=cuspProduct ∧ ({contacts}:List ℕ).prod=contactProduct := by decide +kernel\n')
 lines.append(f'theorem exact_costed_main_sign : (v:ℤ)^72*|delta|^20 < (u:ℤ)^80*(cuspProduct:ℤ)^144*(contactProduct:ℤ)^9 := by decide +kernel\n')
 lines.append(f'theorem negative_costed_main : Real.log (v:ℝ)-(5/18)*(4*Real.log (u:ℝ)-Real.log |(delta:ℝ)|)-2*Real.log (cuspProduct:ℝ)-Real.log (contactProduct:ℝ)/8 < 0 := by\n  apply Logarithm.costed_main_negative\n  all_goals norm_num [u,v,delta,cuspProduct,contactProduct]\n')
 # The final log lemma may require the integer certificate explicitly; generated
 # application is adjusted to cast this exact sign rather than recompute floats.
 lines.append(f'end Row{idx}\nend ArithCoh.Parshin.AbsoluteBudgetCorestriction.Rows\n')
 p=OUT/'Rows'/f'Row{idx}.lean';p.parent.mkdir(exist_ok=True);p.write_text('\n'.join(lines))
print('Rows',len(rows),flush=True)
