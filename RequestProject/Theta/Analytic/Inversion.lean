module

public import RequestProject.Theta.Analytic.GenusOne
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The theta inversion formula (roadmap row D01, analytic half)

Faltings p. 401: `θ(-Z⁻¹, -Z⁻¹z) = √det(-iZ) · e^{πi zᵀZ⁻¹z} · θ(Z, z)`.

* `ThetaInversionFormula ι`: the precise statement in `g = card ι` variables, with the branch of
  `√det(-iZ)` fixed as the continuous square root on the (convex, hence simply connected)
  Siegel space that is positive at `Z = iY`. The proof needs Poisson summation on `ℝ^g`
  together with the Fourier transform of a Gaussian with a complex symmetric matrix; Mathlib
  only has the one-dimensional Poisson formula (`Real.tsum_eq_tsum_fourier`). **This is the
  isolated open step of D01's analytic half.**
* `thetaInversionFormula_of_unique`: the formula is proved for `g = 1`, from Mathlib's
  `jacobiTheta₂_functional_equation`, with `√(-iτ)` the principal branch.
-/

@[expose] public noncomputable section

open Complex Matrix Set
open scoped Real

namespace ArithCoh.Theta

/-- **Theta inversion formula** in `card ι` variables (Faltings p. 401), with the branch of
`√det(-iZ)` given by a continuous square root on the Siegel space, positive on `Z = iY`. -/
def ThetaInversionFormula (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ s : Matrix ι ι ℂ → ℂ,
    (∀ Z, IsSiegel Z → s Z ^ 2 = ((-I) • Z).det) ∧
    ContinuousOn s {Z | IsSiegel Z} ∧
    (∀ Z, IsSiegel Z → (∀ i j, (Z i j).re = 0) → 0 < (s Z).re) ∧
    ∀ Z, IsSiegel Z → ∀ z : ι → ℂ,
      riemannTheta (-Z⁻¹) (-(Z⁻¹ *ᵥ z)) =
        s Z * cexp (π * I * (z ⬝ᵥ (Z⁻¹ *ᵥ z))) * riemannTheta Z z

section GenusOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- The principal square root `(-i τ)^{1/2}` of the `1 × 1` determinant. -/
def sqrtDetGenusOne (Z : Matrix ι ι ℂ) : ℂ := (-I * Z default default) ^ (1 / 2 : ℂ)

theorem isSiegel_unique_im_pos {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) :
    0 < (Z default default).im := by
  have := hZ.2.diag_pos (i := default)
  simpa using this

theorem re_neg_I_mul_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-I * τ).re := by
  simpa [Complex.mul_re] using hτ

theorem det_neg_I_smul_unique (Z : Matrix ι ι ℂ) :
    ((-I) • Z).det = -I * Z default default := by
  rw [det_unique]; rfl

/-- **Theta inversion for `g = 1`.** -/
theorem riemannTheta_inversion_unique {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) (z : ι → ℂ) :
    riemannTheta (-Z⁻¹) (-(Z⁻¹ *ᵥ z)) =
      sqrtDetGenusOne Z * cexp (π * I * (z ⬝ᵥ (Z⁻¹ *ᵥ z))) * riemannTheta Z z := by
  set τ := Z default default with hτdef
  set w := z default
  have hτ : τ ≠ 0 := fun h => by
    have := isSiegel_unique_im_pos hZ
    rw [← hτdef, h] at this
    simp at this
  have hinv : (Z⁻¹) default default = τ⁻¹ := by
    rw [inv_subsingleton, diagonal_apply_eq, Ring.inverse_eq_inv']
  have hmv : (Z⁻¹ *ᵥ z) default = τ⁻¹ * w := by
    rw [mulVec, dotProduct, Fintype.sum_unique, hinv]
  have hdot : z ⬝ᵥ (Z⁻¹ *ᵥ z) = w ^ 2 / τ := by
    rw [dotProduct, Fintype.sum_unique, hmv]
    change w * (τ⁻¹ * w) = w ^ 2 / τ
    field_simp
  rw [riemannTheta_jacobiTheta₂, riemannTheta_jacobiTheta₂, Pi.neg_apply, hmv,
    Matrix.neg_apply, hinv, hdot, jacobiTheta₂_neg_left,
    jacobiTheta₂_functional_equation w τ]
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [hτ]
  unfold sqrtDetGenusOne
  rw [← hτdef]
  have he : cexp (π * I * (w ^ 2 / τ)) * cexp (-π * I * w ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have h1 : τ⁻¹ * w = w / τ := by ring
  have h2 : -τ⁻¹ = -1 / τ := by ring
  rw [h1, h2]
  calc jacobiTheta₂ (w / τ) (-1 / τ)
      = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
          (cexp (π * I * (w ^ 2 / τ)) * cexp (-π * I * w ^ 2 / τ)) *
          jacobiTheta₂ (w / τ) (-1 / τ) := by
        rw [he, mul_one_div_cancel hs]; ring
    _ = _ := by ring

/-- `ThetaInversionFormula` holds in genus one. -/
theorem thetaInversionFormula_of_unique : ThetaInversionFormula ι := by
  refine ⟨sqrtDetGenusOne, fun Z _ => ?_, ?_, fun Z hZ hre => ?_,
    fun Z hZ z => riemannTheta_inversion_unique hZ z⟩
  · rw [det_neg_I_smul_unique, sqrtDetGenusOne, ← Complex.cpow_nat_mul]
    norm_num
  · intro Z hZ
    have hpos := re_neg_I_mul_pos (isSiegel_unique_im_pos hZ)
    have hc : ContinuousAt (fun Z : Matrix ι ι ℂ => -I * Z default default) Z :=
      (continuous_const.mul (continuous_apply_apply default default)).continuousAt
    have h2 : ContinuousAt (fun x : ℂ => x ^ (1 / 2 : ℂ)) (-I * Z default default) :=
      continuousAt_cpow_const (Or.inl hpos)
    exact (h2.comp (f := fun Z : Matrix ι ι ℂ => -I * Z default default) hc).continuousWithinAt
  · have hpos := re_neg_I_mul_pos (isSiegel_unique_im_pos hZ)
    have hr : -I * Z default default = ((-I * Z default default).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Complex.mul_im, hre default default]
    unfold sqrtDetGenusOne
    rw [hr, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
    exact Real.rpow_pos_of_pos hpos _

end GenusOne

end ArithCoh.Theta
