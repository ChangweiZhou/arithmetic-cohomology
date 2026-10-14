#!/usr/bin/env python3
"""Specialize the two-primary-error diagnostic to the actual prime rows."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
rows=json.loads((ROOT/'docs/Parshin/sources/mw_division_frobenius_20261014/attachment/frobenius_results.json').read_text())['rows']
primes=sorted({r['p'] for r in rows})
text='import RequestProject.Parshin.MWDivisionFrobenius.DyadicDiagnostic\n'
text+=''.join(f'import RequestProject.Parshin.MWDivisionFrobenius.Primes.P{p}\n' for p in primes)
text+='noncomputable section\nset_option autoImplicit false\nnamespace ArithCoh.Parshin.MWDivisionFrobenius.Primes\n'
for p in primes:
    text+=f'namespace P{p}\nlocal instance : Fact (Nat.Prime {p}) := ⟨by decide +kernel⟩\n'
    for row in [r for r in rows if r['p']==p]:
        z,d,M,sign,twiceN=row['z'],row['d'],row['odd_coefficient_modulus'],row['ordered_prym_character']*row['sign'],2*row['N_C']
        text+=f'''namespace Row{z}
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • (({d}:ℤ) • Q)=
      (2^s:ℤ) • (({sign}:ℤ) • (({twiceN}:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    ({M}:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • (({d}:ℤ) • Q)=(2^s:ℤ) • ((2*({d}:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : {M} ∣ addOrderOf (({d}:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q {d} {M} r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row{z}
'''
    text+=f'end P{p}\n'
text+='end ArithCoh.Parshin.MWDivisionFrobenius.Primes\n'
(ROOT/'RequestProject/Parshin/MWDivisionFrobenius/DyadicRows.lean').write_text(text)
print('Generated 38 dyadic specialization diagnostics')
