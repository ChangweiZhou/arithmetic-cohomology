#!/usr/bin/env python3
"""Emit kernel-checkable exclusions for fully searched campaign profiles."""
from pathlib import Path
import importlib.util,json,re
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'docs/Parshin/sources/exact_norm_campaign_20261011'
spec=importlib.util.spec_from_file_location('norm_design',OUT/'design_generator.py')
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
rows=json.loads((OUT/'results.json').read_text())['rows']
rows=[r for r in rows if r['allocation_status']=='finite_allocations_finished']
s='''import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.ExactNormStress
open scoped Pointwise
'''
for i,row in enumerate(rows):
 N=row['T0'];UC,UD,UE,UF=row['seed']['U_chunks'];fs=row['seed']['T0_factor_blocks']
 ds=G.block_divisors(fs,N,65536)
 s+=f'\n/-- Exhausted source A={row["A"]}, b={row["b"]}, chunks {UC},{UD},{UE},{UF}. -/\ndef divisors{i} : Finset ℕ := '+'{'+','.join(map(str,ds))+'}\n'
 s+=f'theorem divisor_certificate{i} : Nat.divisors {N}=divisors{i} := by\n'
 for j,(q,e) in enumerate(fs):s+=f'  have hp{j} : Nat.Prime {q} := by norm_num\n'
 product='*'.join(f'{q}^{e}' if e>1 else str(q) for q,e in fs)
 s+=f'  rw [show {N}={product} by norm_num]\n'
 terms=['Nat.divisors_mul']+[f'hp{j}.divisors_sq' if e==2 else f'Nat.divisors_prime_pow hp{j}' if e>1 else f'hp{j}.divisors' for j,(q,e) in enumerate(fs)]
 s+='  simp only ['+', '.join(terms)+']\n  decide\n'
 s+=f'''theorem finite_exclusion{i} : ∀ C0 ∈ divisors{i}, ∀ D0 ∈ divisors{i},
    C0*D0 ∣ {N} → ¬ {UE}^4 ∣ (C0*{UC}^4)^2+(D0*{UD}^4)^2 := by decide

theorem no_allocation{i} (C0 D0 : ℕ) (h : C0*D0 ∣ {N}) :
    ¬ {UE}^4 ∣ (C0*{UC}^4)^2+(D0*{UD}^4)^2 := by
  have hC : C0 ∈ divisors{i} := by
    rw [←divisor_certificate{i}, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_right C0 D0) h, by norm_num⟩
  have hD : D0 ∈ divisors{i} := by
    rw [←divisor_certificate{i}, Nat.mem_divisors]
    exact ⟨dvd_trans (dvd_mul_left D0 C0) h, by norm_num⟩
  exact finite_exclusion{i} C0 hC D0 hD h
'''
s+='\nend ArithCoh.Parshin.ExactNormStress\n'
s+='\n'.join('#print axioms ArithCoh.Parshin.ExactNormStress.'+n for n in re.findall(r'^theorem (\w+)',s,re.M))+'\n'
(ROOT/'RequestProject/Parshin/ExactNormStress/Exclusions.lean').write_text(s)
print('Fully exhausted source/chunk profiles:',len(rows))
