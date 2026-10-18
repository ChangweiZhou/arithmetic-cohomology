import ActualInitialThetaWeightedDeterminant
import Mathlib.RingTheory.Valuation.Integral

/-!
# Native integral coefficients in the actual p-adic algebraic closure

This is the arithmetic bridge needed for finite support of the ORIGINAL
weighted determinant family. The closure norm is spectral, whereas the
number-field completion has a residue-cardinality norm: no isometry between
these two normalizations is assumed. Instead, actual integrality over Z_p
is sent through the actual algebraic embedding, and a monic polynomial proves
the closure norm bound. A genuine integral unit therefore has closure norm1.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iut.SourceFaithful.ActualInitialThetaWeightedIntegralNorm
open Polynomial NumberField Iut.LocalConstruct
open ActualLocalFieldRealization

variable (p : Nat.Primes)

/- The algebraic closure already carries the canonical Z_p/Q_p scalar tower.
Installing a second Algebra.toSMul would conflict with its existing scalar action. -/

/-- The actual embedding of Z_p has spectral norm at most1. -/
theorem integer_map_norm (r : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (PadicAlgCl p) r‖ ≤ 1 := by
  change ‖algebraMap ℚ_[p] (PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] r)‖ ≤ 1
  rw [PadicAlgCl.norm_extends]
  exact PadicInt.norm_le_one r

/-- A monic integral equation bounds the ACTUAL closure's spectral norm. -/
theorem norm_le_one_of_integral {x : PadicAlgCl p} (hx : IsIntegral ℤ_[p] x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  have hn : f.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c ≠ 0 := hm.ne_zero_of_C
    have hf' : algebraMap ℤ_[p] (PadicAlgCl p) c = 0 := by simpa using hf
    apply hc
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
    rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)]
    exact hf'
  change f.eval₂ (algebraMap ℤ_[p] (PadicAlgCl p)) x = 0 at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree,
    map_one, one_mul, add_eq_zero_iff_eq_neg] at hf
  let v : Valuation (PadicAlgCl p) NNReal := (PadicAlgCl.valued p).v
  have hv := congrArg v hf
  simp only [Valuation.map_neg, map_pow] at hv
  have hbound : v x ≤ 1 := by
    contrapose! hv
    refine ne_of_lt (v.map_sum_lt ?_ ?_)
    · simp [hn, (hv.trans' zero_lt_one).ne']
    · simp only [Finset.mem_range, map_mul, map_pow]
      intro n hni
      refine mul_lt_of_le_one_of_lt ?_ (pow_lt_pow_right₀ hv hni)
      exact_mod_cast integer_map_norm p (f.coeff n)
  exact_mod_cast hbound

section Completion
universe u
variable {F : Type u} [Field F] [NumberField F]
variable (w : FinitePlace F) [hw : Fact (residueChar w = p)]
local instance : Algebra ℚ_[p] (completionAt F w) := padicAlgebra hw.out
local instance : Algebra ℤ_[p] (completionAt F w) :=
  ((algebraMap ℚ_[p] (completionAt F w)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
local instance : IsScalarTower ℤ_[p] ℚ_[p] (completionAt F w) :=
  IsScalarTower.of_algebraMap_eq (R := ℤ_[p]) (S := ℚ_[p]) (A := completionAt F w) (fun _ => rfl)

/-- Genuine Z_p-integrality survives the actual completion embedding. -/
theorem completion_norm_le_one {x : completionAt F w} (hx : IsIntegral ℤ_[p] x) :
    ‖completionEmbedding p w x‖ ≤ 1 := by
  apply norm_le_one_of_integral p
  exact hx.map (completionEmbedding p w)

/-- BOTH unit and inverse integral gives norm1, without changing normalizations. -/
theorem completion_unit_norm {x : (completionAt F w)ˣ}
    (hx : IsIntegral ℤ_[p] (x : completionAt F w))
    (hi : IsIntegral ℤ_[p] ((x⁻¹ : (completionAt F w)ˣ) : completionAt F w)) :
    ‖completionEmbedding p w (x : completionAt F w)‖ = 1 := by
  apply le_antisymm (completion_norm_le_one p w hx)
  have h := completion_norm_le_one p w hi
  rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.mpr
    ((map_ne_zero (completionEmbedding p w)).mpr x.ne_zero))).mp h

end Completion
end Iut.SourceFaithful.ActualInitialThetaWeightedIntegralNorm
