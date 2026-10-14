import RequestProject.Parshin.MWDivisionFrobenius.DyadicDiagnostic
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P11
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P19
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P23
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P31
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P43
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P47
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P59
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P67
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P71
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P79
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P83
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P103
import RequestProject.Parshin.MWDivisionFrobenius.Primes.P107
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Primes
namespace P11
local instance : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
namespace Row3
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((6:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((6:ℤ) • Q)=(2^s:ℤ) • ((2*(6:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 6 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row3
namespace Row7
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((24:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row7
end P11
namespace P19
local instance : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
namespace Row1
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((10:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((10:ℤ) • Q)=(2^s:ℤ) • ((2*(10:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 10 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row1
namespace Row5
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row5
namespace Row9
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((40:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 5 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row9
end P19
namespace P23
local instance : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
namespace Row8
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((12:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((12:ℤ) • Q)=(2^s:ℤ) • ((2*(12:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((12:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 12 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row8
namespace Row12
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row12
namespace Row13
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((10:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((48:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((10:ℤ) • Q)=(2^s:ℤ) • ((2*(10:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 10 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row13
end P23
namespace P31
local instance : Fact (Nat.Prime 31) := ⟨by decide +kernel⟩
namespace Row11
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row11
namespace Row12
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row12
namespace Row16
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((64:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row16
end P31
namespace P43
local instance : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
namespace Row2
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 11 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row2
namespace Row5
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 11 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row5
namespace Row14
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((10:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((88:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (11:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((10:ℤ) • Q)=(2^s:ℤ) • ((2*(10:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 11 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 10 11 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row14
end P43
namespace P47
local instance : Fact (Nat.Prime 47) := ⟨by decide +kernel⟩
namespace Row7
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((10:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((10:ℤ) • Q)=(2^s:ℤ) • ((2*(10:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((10:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 10 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row7
namespace Row12
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((16:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((16:ℤ) • Q)=(2^s:ℤ) • ((2*(16:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 16 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row12
namespace Row13
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((18:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((96:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((18:ℤ) • Q)=(2^s:ℤ) • ((2*(18:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((18:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 18 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row13
end P47
namespace P59
local instance : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩
namespace Row7
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (15:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 15 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 15 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row7
namespace Row13
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (15:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 15 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 15 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row13
namespace Row17
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((12:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((120:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((12:ℤ) • Q)=(2^s:ℤ) • ((2*(12:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((12:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 12 5 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row17
end P59
namespace P67
local instance : Fact (Nat.Prime 67) := ⟨by decide +kernel⟩
namespace Row1
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 17 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row1
namespace Row3
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 17 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row3
namespace Row10
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((22:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((136:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (17:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((22:ℤ) • Q)=(2^s:ℤ) • ((2*(22:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 17 ∣ addOrderOf ((22:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 22 17 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row10
end P67
namespace P71
local instance : Fact (Nat.Prime 71) := ⟨by decide +kernel⟩
namespace Row1
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((16:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((16:ℤ) • Q)=(2^s:ℤ) • ((2*(16:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 16 9 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row1
namespace Row3
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((6:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((6:ℤ) • Q)=(2^s:ℤ) • ((2*(6:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 6 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row3
namespace Row5
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((144:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (3:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 3 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 3 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row5
end P71
namespace P79
local instance : Fact (Nat.Prime 79) := ⟨by decide +kernel⟩
namespace Row2
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((14:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((14:ℤ) • Q)=(2^s:ℤ) • ((2*(14:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((14:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 14 5 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row2
namespace Row5
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((16:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((16:ℤ) • Q)=(2^s:ℤ) • ((2*(16:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 16 5 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row5
namespace Row12
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((160:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (5:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 5 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 5 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row12
end P79
namespace P83
local instance : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
namespace Row1
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((2:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (21:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((2:ℤ) • Q)=(2^s:ℤ) • ((2*(2:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 21 ∣ addOrderOf ((2:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 2 21 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row1
namespace Row8
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((6:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (7:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((6:ℤ) • Q)=(2^s:ℤ) • ((2*(6:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 7 ∣ addOrderOf ((6:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 6 7 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row8
namespace Row9
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((168:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (7:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 7 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 7 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row9
end P83
namespace P103
local instance : Fact (Nat.Prime 103) := ⟨by decide +kernel⟩
namespace Row5
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row5
namespace Row11
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((28:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((28:ℤ) • Q)=(2^s:ℤ) • ((2*(28:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((28:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 28 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row11
namespace Row15
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((8:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((208:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (1:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((8:ℤ) • Q)=(2^s:ℤ) • ((2*(8:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 1 ∣ addOrderOf ((8:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 8 1 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row15
end P103
namespace P107
local instance : Fact (Nat.Prime 107) := ⟨by decide +kernel⟩
namespace Row9
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((16:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (27:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((16:ℤ) • Q)=(2^s:ℤ) • ((2*(16:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 27 ∣ addOrderOf ((16:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 16 27 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row9
namespace Row13
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((4:ℤ) • Q)=
      (2^s:ℤ) • ((-1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((4:ℤ) • Q)=(2^s:ℤ) • ((2*(4:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((4:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 4 9 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row13
namespace Row16
/-- Conditional on the actual dyadic geometric specialization. Both sides
may differ integrally by two-primary torsion; that error is allowed here. -/
theorem dyadic_coefficient_diagnostic (Q : Point) (a : ℤ) (r s t : ℕ)
    (hgeom : (2^s:ℤ) • ((24:ℤ) • Q)=
      (2^s:ℤ) • ((1:ℤ) • ((216:ℕ) • T-(4:ℕ) • S)))
    (hcleared : (2^t:ℤ) • ((2^r:ℤ) • Q)=(2^t:ℤ) • (a • P)) :
    (9:ℤ) ∣ a-2^(r+1) := by
  have hshadow : (2^s:ℤ) • ((24:ℤ) • Q)=(2^s:ℤ) • ((2*(24:ℤ)) • P) := by
    have h := hgeom.trans (congrArg (fun U : Point => (2^s:ℤ) • U) actual_signed_shadow)
    norm_num only [Int.reduceMul] at *
    exact_mod_cast h
  have hmod : 9 ∣ addOrderOf ((24:ℤ) • P) := by exact_mod_cast coefficient_modulus
  exact Diagnostic.coefficient_after_two_primary_errors P Q 24 9 r s t a
    hshadow hcleared hmod (by decide +kernel)
end Row16
end P107
end ArithCoh.Parshin.MWDivisionFrobenius.Primes
