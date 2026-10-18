module

public import RequestProject.Archimedean.WentworthBilinearCollar
public import RequestProject.Archimedean.WentworthBilinearLogPolar
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Geometric harmonic Wronskian conservation from actual bilinear Green

For two genuinely smooth harmonic fields, the skew normal flux is
independent of the radius through a harmonic collar. No Fourier
model or supplied boundary operator is used.
-/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

theorem periodic_harmonic_mixedWronskian_const
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (T : ℝ) (hT : 0 ≤ T)
    (huP : ∀ t, Function.Periodic (fun θ => u (t, θ)) T)
    (hvP : ∀ t, Function.Periodic (fun θ => v (t, θ)) T)
    (a b c : ℝ) (hab : a ≤ b)
    (huH : ∀ p ∈ Icc (a, c) (b, c + T), laplace u p = 0)
    (hvH : ∀ p ∈ Icc (a, c) (b, c + T), laplace v p = 0) :
    mixedNormalFlux u v T b - mixedNormalFlux v u T b =
      mixedNormalFlux u v T a - mixedNormalFlux v u T a := by
  have hUV := periodic_bilinear_green_shift hu hv T hT huP hvP a b c hab
  have hVU := periodic_bilinear_green_shift hv hu T hT hvP huP a b c hab
  have hInt :
      (∫ p in Icc (a, c) (b, c + T),
        mixedEnergy u v p + u p * laplace v p) =
      (∫ p in Icc (a, c) (b, c + T),
        mixedEnergy v u p + v p * laplace u p) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro p hp
    calc
      mixedEnergy u v p + u p * laplace v p = mixedEnergy u v p := by
        rw [hvH p hp, mul_zero, add_zero]
      _ = mixedEnergy v u p := mixedEnergy_symm u v p
      _ = mixedEnergy v u p + v p * laplace u p := by
        rw [huH p hp, mul_zero, add_zero]
  rw [hUV, hVU] at hInt
  linarith

theorem roundAnnulus_harmonic_mixedWronskian_const
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (a b : ℝ) (hab : a ≤ b)
    (huH : ∀ z ∈ roundAnnulus a b, laplace u z = 0)
    (hvH : ∀ z ∈ roundAnnulus a b, laplace v z = 0) :
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b -
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) b =
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) a -
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) a := by
  have hUV := roundAnnulus_bilinear_green hu hv a b hab
  have hVU := roundAnnulus_bilinear_green hv hu a b hab
  have hm : MeasurableSet (roundAnnulus a b) := by
    unfold roundAnnulus roundRadius
    measurability
  have hInt :
      (∫ z in roundAnnulus a b,
        mixedEnergy u v z + u z * laplace v z) =
      (∫ z in roundAnnulus a b,
        mixedEnergy v u z + v z * laplace u z) := by
    apply setIntegral_congr_fun hm
    intro z hz
    calc
      mixedEnergy u v z + u z * laplace v z = mixedEnergy u v z := by
        rw [hvH z hz, mul_zero, add_zero]
      _ = mixedEnergy v u z := mixedEnergy_symm u v z
      _ = mixedEnergy v u z + v z * laplace u z := by
        rw [huH z hz, mul_zero, add_zero]
  rw [hUV, hVU] at hInt
  linarith

end ArithCoh.Archimedean.WentworthCollar
end
