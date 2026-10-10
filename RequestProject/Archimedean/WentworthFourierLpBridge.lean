module

public import RequestProject.Archimedean.WentworthInfiniteFourierDomain
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped NNReal ENNReal

set_option autoImplicit false

/-!
# Wentworth: connect the accepted Fourier ℓ² subtype to actual Mathlib lp

The earlier kernel-checked Fourier model uses a proved square-summability
predicate on raw real sequences. We connect it to an actual complete normed
space lp (fun n : ℕ => ℝ) 2, rather than silently assigning that
structure to a subtype.

This bridge is needed before applying the genuine Banach-algebra
small-perturbation inverse to the unbounded Fourier graph domain.

The underlying real one-sided coefficients still require a separate
Parseval comparison with complex ± frequencies on the geometric circle.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHilbert

open ArithCoh.Archimedean.WentworthFourierDomain

abbrev H := lp (fun _ : ℕ => ℝ) 2

/-- Literal equivalence of the two ℓ² coefficient predicates. -/
theorem memℓp_two_iff_squareSummable (f : ℕ → ℝ) :
    Memℓp f (2 : ENNReal) ↔ SquareSummable f := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [SquareSummable]
  convert Iff.rfl using 1
  simp

/-- The accepted raw-sequence subtype is in bijection with genuine
Mathlib Hilbert ℓ². This is not just a choice of an arbitrary norm. -/
def rawToHilbert : FourierL2 ≃ H where
  toFun f := ⟨f.val, (memℓp_two_iff_squareSummable f.val).2 f.property⟩
  invFun f := ⟨(f : ℕ → ℝ), (memℓp_two_iff_squareSummable f).1 (lp.memℓp f)⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

theorem hilbert_squareSummable (f : H) :
    SquareSummable (fun n => f n) :=
  (memℓp_two_iff_squareSummable f).1 (lp.memℓp f)

/-- Squared norm is the actual Fourier coefficient energy. -/
theorem norm_sq_eq_energy (f : H) :
    ‖f‖ ^ 2 = ∑' n : ℕ, (f n)^2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal))
    (by norm_num : 0 < (2 : ENNReal).toReal) f
  simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using h

/-- Realize the previously checked outward Fourier multiplier
as an everywhere-defined endomorphism of actual ℓ². -/
def outwardHilbert (t : ℝ) (ht : 0 ≤ t) (g : H) : H :=
  ⟨outward t (fun n => g n),
    (memℓp_two_iff_squareSummable _).2
      (outward_squareSummable t ht _ (hilbert_squareSummable g))⟩

@[simp] theorem outwardHilbert_apply (t : ℝ) (ht : 0 ≤ t)
    (g : H) (n : ℕ) :
    outwardHilbert t ht g n = outward t (fun j => g j) n := rfl

/-- The diagonal outward map is contractive in the genuine lp norm. -/
theorem outwardHilbert_norm_le (t : ℝ) (ht : 0 ≤ t)
    (g : H) : ‖outwardHilbert t ht g‖ ≤ ‖g‖ := by
  have h := outward_energy_le t ht (fun n => g n) (hilbert_squareSummable g)
  have hs : ‖outwardHilbert t ht g‖^2 ≤ ‖g‖^2 := by
    rw [norm_sq_eq_energy (outwardHilbert t ht g), norm_sq_eq_energy g]
    simpa only [outwardHilbert_apply] using h
  nlinarith [norm_nonneg (outwardHilbert t ht g), norm_nonneg g]

end ArithCoh.Archimedean.WentworthHilbert

end
