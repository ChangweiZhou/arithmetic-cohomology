import RequestProject.Parshin.PrymDoubleConic.Compatibility
import RequestProject.Parshin.PrymDoubleConic.CompactMetric
import Mathlib.Data.Complex.Basic

/-! The actual infinity-chart polynomial has no complex singular point on the
compact real parameter tail. This supplies the smooth locus on which the standard geometric
Hodge-metric continuity realization is applied. It is not a supplied final
smoothness or height hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymDoubleConic

open Certificates

variable {K : Type} [Field K] [CharZero K]

def infinityAffine (r x y : K) : K := f x y - r^2*(q x y)^2
def infinityAffineX (r x y : K) : K := fX x y - 2*r^2*q x y
def infinityAffineY (r x y : K) : K := fY x y + 4*r^2*y*q x y

private theorem criticalValue_complex_ofReal (T : ℝ) :
    ((p T : ℝ) : ℂ) = p (T : ℂ) := by
  simp [p]

/-- All complex affine points are nonsingular for every real parameter in
the compact tail, including the limiting quartic at r=0. -/
theorem infinityAffine_smooth_on_tail (r : InfinityTail) (x y : ℂ) :
    infinityAffine (r.val : ℂ) x y ≠ 0 ∨
      infinityAffineX (r.val : ℂ) x y ≠ 0 ∨
      infinityAffineY (r.val : ℂ) x y ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hG,hX,hY⟩ := h
  by_cases hr : r.val = 0
  · have hf := affine_f_smooth x y
    simp [infinityAffine, infinityAffineX, infinityAffineY, hr] at hG hX hY
    exact hf.elim (fun h => h hG) (fun h => h.elim (fun h => h hX) (fun h => h hY))
  · have hrpos : (0 : ℝ) < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : (12 : ℝ) ≤ r.val⁻¹ := by
      have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1/12) hrpos).2 r.property.2
      norm_num at h
      exact h
    let T : ℝ := r.val⁻¹^2
    have hT : 128 ≤ T := by dsimp [T]; nlinarith
    have hTrReal : T*r.val^2 = 1 := by dsimp [T]; field_simp [hr]
    have hTr : (T : ℂ)*(r.val : ℂ)^2 = 1 := by exact_mod_cast hTrReal
    have hTne : (T : ℂ) ≠ 0 := by
      exact_mod_cast (show T ≠ 0 by dsimp [T]; exact pow_ne_zero _ (inv_ne_zero hr))
    have hF : affinePencil (T : ℂ) x y =
        -(T : ℂ)*infinityAffine (r.val : ℂ) x y := by
      dsimp [affinePencil, infinityAffine]
      linear_combination -(q x y)^2*hTr
    have hFX : affineGradientX (T : ℂ) x y =
        -(T : ℂ)*infinityAffineX (r.val : ℂ) x y := by
      dsimp [affineGradientX, infinityAffineX]
      linear_combination -2*q x y*hTr
    have hFY : affineGradientY (T : ℂ) x y =
        -(T : ℂ)*infinityAffineY (r.val : ℂ) x y := by
      dsimp [affineGradientY, infinityAffineY]
      linear_combination 4*y*q x y*hTr
    have hSing : affinePencil (T : ℂ) x y = 0 ∧ affineGradientX (T : ℂ) x y = 0 ∧
        affineGradientY (T : ℂ) x y = 0 := by
      rw [hF,hFX,hFY,hG,hX,hY,mul_zero]
      exact ⟨rfl,rfl,rfl⟩
    obtain ⟨ha,hc,hValue⟩ := (affine_singular_iff hTne).mp hSing
    have hpComplex : p (T : ℂ) = 0 := by rw [hValue]; exact critical_value_annihilates ha hc
    have hp : p T = 0 := by
      apply Complex.ofReal_injective
      simpa only [criticalValue_complex_ofReal, Complex.ofReal_zero] using hpComplex
    rw [← criticalReal_eq_certified] at hp
    exact criticalReal_ne_zero T hT hp

/-- Homogeneous infinity-chart partials on Y=1,Z=0. -/
def infinityChartX (_r x : K) : K := 4*x^3+3*x^2
def infinityChartY (r x : K) : K := x^3+4-4*r^2
def infinityChartZ (r x : K) : K := 1+2*r^2*x

theorem infinityChart_smooth (r x : K) :
    infinityChartX r x ≠ 0 ∨ infinityChartY r x ≠ 0 ∨ infinityChartZ r x ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hx,hy,hz⟩ := h
  by_cases hr : r = 0
  · simp [infinityChartZ,hr] at hz
  · let T := r⁻¹^2
    have hTr : T*r^2 = 1 := by dsimp [T]; field_simp [hr]
    have hFX : infinityGradientX x T = -T*infinityChartX r x := by
      rfl
    have hFY : infinityGradientY x T = -T*infinityChartY r x := by
      dsimp [infinityGradientY,infinityChartY]
      linear_combination -4*hTr
    have hFZ : infinityGradientZ x T = -T*infinityChartZ r x := by
      dsimp [infinityGradientZ,infinityChartZ]
      linear_combination 2*x*hTr
    have hs := infinity_no_singular x T
    rw [hFX,hFY,hFZ,hx,hy,hz,mul_zero] at hs
    simp at hs

/-- The remaining projective point Y=Z=0 has a nonzero X-partial. -/
theorem infinityChart_Y_zero_smooth {X : K} (hX : X ≠ 0) :
    4*X^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hX)

end ArithCoh.Parshin.PrymDoubleConic
