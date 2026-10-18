module

public import RequestProject.Jorgenson.ForwardSquareSpectralZetaDirichlet
public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Original Fourier eigenvalue index versus the square Epstein lattice

This source identifies the ACTUAL Fourier frequency index of the
constructed closed complex-torus Laplacian with the original lattice
ℤ², preserving its sole zero frequency. It also computes the exact
spectral scaling 4*pi² from the *literal* flat-torus eigenvalue
formula, rather than postulating a heat-kernel normalization.

No spectral determinant, theta/eta value or paper constant is an
input. The only exclusion is the genuine zero eigenvalue.

This new source is UNCOMPILED by request. It does not revise any
previously accepted spectrum/heat/Mellin producer.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The actual two integer frequencies of the closed geometric
flat-torus operator, with the original order of the two coordinates. -/
def squareFrequencyPairEquiv : FlatTorusFrequency ≃ ℤ × ℤ :=
  finTwoArrowEquiv ℤ

theorem squareFrequencyPairEquiv_apply (k : FlatTorusFrequency) :
    squareFrequencyPairEquiv k = (k 0, k 1) := rfl

theorem squareFrequencyPairEquiv_zero :
    squareFrequencyPairEquiv (0 : FlatTorusFrequency) = (0,0) := rfl

/-- The original DIFFERENTIAL operator's square Fourier eigenvalue
is exactly 4*pi² times the reciprocal-power quadratic form. -/
theorem squareEigenvalue_eq_originalQuadratic (k : FlatTorusFrequency) :
    squareEigenvalue k =
      (4 * Real.pi ^ 2) *
        ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) := by
  unfold squareEigenvalue flatTorusEigenvalue
  norm_num
  ring

/-- Nonzero geometric eigenvalues correspond PRECISELY to nonzero
integer pairs, with no inserted or lost modes. -/
theorem squareEigenvalue_nonzero_iff_pair_nonzero (k : FlatTorusFrequency) :
    squareEigenvalue k ≠ 0 ↔
      squareFrequencyPairEquiv k ≠ (0,0) := by
  have hz := flatTorusFrequencyEigenvalue_zero_iff
    0 1 one_ne_zero k
  change squareEigenvalue k = 0 ↔ k = 0 at hz
  constructor
  · intro h hp
    have hk : k = 0 := squareFrequencyPairEquiv.injective
      (by simpa only [squareFrequencyPairEquiv_zero] using hp)
    exact h (hz.mpr hk)
  · intro h hk
    exact h (by
      have heq : k = 0 := hz.mp hk
      simp only [heq, squareFrequencyPairEquiv_zero])

/-- Exact equivalence between the genuine positive spectral index
and the ORIGINAL punctured integral square lattice. -/
def squarePositiveIndexPairEquiv :
    PositiveIndex squareEigenvalue ≃
      {p : ℤ × ℤ // p ≠ (0,0)} where
  toFun k :=
    ⟨squareFrequencyPairEquiv k.val,
      (squareEigenvalue_nonzero_iff_pair_nonzero k.val).mp k.property⟩
  invFun p :=
    ⟨squareFrequencyPairEquiv.symm p.val,
      (squareEigenvalue_nonzero_iff_pair_nonzero
        (squareFrequencyPairEquiv.symm p.val)).mpr
          (by simpa only [Equiv.apply_symm_apply] using p.property)⟩
  left_inv k := Subtype.ext (squareFrequencyPairEquiv.symm_apply_apply k.val)
  right_inv p := Subtype.ext (squareFrequencyPairEquiv.apply_symm_apply p.val)

/-- The original positive eigenvalue has a positive quadratic factor,
as a consequence of the *actual* zero-mode theorem. -/
theorem squarePositiveIndex_quadratic_pos
    (k : PositiveIndex squareEigenvalue) :
    0 < ((k.val 0 : ℝ) ^ 2 + (k.val 1 : ℝ) ^ 2) := by
  have hnonneg :
      0 ≤ ((k.val 0 : ℝ) ^ 2 + (k.val 1 : ℝ) ^ 2) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hne :
      ((k.val 0 : ℝ) ^ 2 + (k.val 1 : ℝ) ^ 2) ≠ 0 := by
    intro heq
    apply k.property
    rw [squareEigenvalue_eq_originalQuadratic, heq, mul_zero]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- The literal 4*pi² factor, including its real zeta power,
is derived from the actual eigenvalues on each positive mode. -/
theorem squarePositiveIndex_inversePower_normalization (s : ℝ)
    (k : PositiveIndex squareEigenvalue) :
    1 / (squareEigenvalue k.val) ^ s =
      (4 * Real.pi ^ 2) ^ (-s) *
        originalSquareEpsteinKernel s
          (squareFrequencyPairEquiv k.val) := by
  let C : ℝ := 4 * Real.pi ^ 2
  let Q : ℝ := (k.val 0 : ℝ) ^ 2 + (k.val 1 : ℝ) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : 0 ≤ Q := (squarePositiveIndex_quadratic_pos k).le
  have hEig : squareEigenvalue k.val = C * Q :=
    squareEigenvalue_eq_originalQuadratic k.val
  have hterm : originalSquareEpsteinKernel s
      (squareFrequencyPairEquiv k.val) = (1 / Q) ^ s := by
    simp only [originalSquareEpsteinKernel,
      squareFrequencyPairEquiv_apply, Q]
  calc
    1 / (squareEigenvalue k.val) ^ s = (C * Q) ^ (-s) := by
      rw [hEig, Real.rpow_neg (mul_nonneg hC hQ), one_div]
    _ = C ^ (-s) * Q ^ (-s) := Real.mul_rpow hC hQ
    _ = C ^ (-s) * (1 / Q) ^ s := by
      rw [one_div, Real.inv_rpow hQ, Real.rpow_neg hQ]
    _ = (4 * Real.pi ^ 2) ^ (-s) *
      originalSquareEpsteinKernel s
        (squareFrequencyPairEquiv k.val) := by
      simp only [C, hterm]

end ArithCoh.Jorgenson.ForwardSquareEpstein
