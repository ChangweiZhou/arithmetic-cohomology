import RequestProject.Archimedean.ThetaFamily.ChosenChartTransitionEvaluation
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorOuterPoint
import RequestProject.Archimedean.ThetaFamily.ChosenChartMovingDisk

/-! The normalized logarithm of the actual original moving-divisor transition.
The final theorem constructs its original ideal frame and a uniform annulus;
its exponential is the evaluation of the genuine inner/outer line transition.
The local Serre/Abel identity remains a separate receiving theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

/-- The exponential convention is fixed literally as exp(2πi c). -/
def divisorLogCocycle (q z : ℂ) : ℂ :=
  Complex.log ((z - q) / z) / ((2 : ℂ) * Real.pi * Complex.I)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)

/-- The branch is derived on the actual separated chart annulus. -/
theorem divisorLogCocycle_exp (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) {q z : ℂ}
    (hq : ‖q‖ < r / 4) (hz : r / 2 ≤ ‖z‖) :
    Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle q z) =
      (z - q) / z := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  have hq' : q ∈ ball D.center (D.radius / 4) := by
    simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hq
  have hz' : D.radius / 2 ≤ ‖z - D.center‖ := by
    simpa only [D, chosenMovingDisk, sub_zero] using hz
  have he := D.movingPointLogTransition_exp C σ hSmooth hq' hz'
  have hk : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hn : ((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle q z =
      Complex.log ((z - q) / z) := by
    unfold divisorLogCocycle
    field_simp
  rw [hn]
  simpa only [D, chosenMovingDisk, AbelChartDisk.movingPointLogTransition,
    AbelChartDisk.movingPointTransition, sub_zero] using he

/-- The parameter derivative retains the original divisor sign and 2πi. -/
theorem divisorLogCocycle_hasDerivAt_parameter (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) {q z : ℂ}
    (hq : ‖q‖ < r / 4) (hz : r / 2 ≤ ‖z‖) :
    HasDerivAt (fun w => divisorLogCocycle w z)
      (-(z - q)⁻¹ / ((2 : ℂ) * Real.pi * Complex.I)) q := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  have hq' : q ∈ ball D.center (D.radius / 4) := by
    simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hq
  have hz' : D.radius / 2 ≤ ‖z - D.center‖ := by
    simpa only [D, chosenMovingDisk, sub_zero] using hz
  have hd := (D.movingPointLogTransition_hasDerivAt_parameter C σ hSmooth hq' hz').div_const
    ((2 : ℂ) * Real.pi * Complex.I)
  simpa only [D, chosenMovingDisk, AbelChartDisk.movingPointLogTransition,
    AbelChartDisk.movingPointTransition, sub_zero, divisorLogCocycle] using hd

theorem divisorLogCocycle_center {z : ℂ} (hz : z ≠ 0) :
    divisorLogCocycle 0 z = 0 := by
  simp [divisorLogCocycle, hz]

/-- A constructed original ideal frame and uniform annulus realize the
normalized logarithm as the genuine divisor-line transition, not a supplied
scalar cocycle or a prescribed frame comparison. -/
theorem tensorDiagonal_exists_logarithmicTransition :
    ∃ (a : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen a))
      (τ : Γ((I).toModules, (X).basicOpen v))
      (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v)) (ε : ℝ),
      (I).toModulesι.app ((X).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p a v ∧
      0 < ε ∧
      (ball (0 : ℂ) ε ⊆ (d).chart.target) ∧
      ∀ q z : ℂ, ‖q‖ < ε / 4 → ε / 2 < ‖z‖ → ‖z‖ < ε →
        ∃ Q : AffineSchemePoint
            ((divisorInnerOpen C σ hSmooth p ((X).basicOpen v)).ι ≫
              tensorStructure C σ hSmooth p)
            (divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ),
          Q.val ≫ (divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ).ι ≫
            (divisorInnerOpen C σ hSmooth p ((X).basicOpen v)).ι =
              productPoint C σ hSmooth p (z, q) ∧
          Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle q z) =
            ((divisorOuterOpen C σ hSmooth p ((X).basicOpen v) τ hτ).topIso.inv ≫
              Q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
              (movingDivisorTransition C σ hSmooth p ((X).basicOpen v) τ hτ) := by
  obtain ⟨a, v, _, τ, hτ, hinc, ε, hε, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  let W : (X).Opens := (X).basicOpen v
  have hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) := hinc
  have hsub : ball (0 : ℂ) ε ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from
      ⟨hz, mem_ball_self hε⟩)).1.1
  refine ⟨a, v, τ, hτ, ε, hinc, hε, hsub, ?_⟩
  intro q z hq hzlower hzupper
  have hqε : ‖q‖ < ε := by linarith
  have hw : (z, q) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε :=
    ⟨by simpa only [mem_ball, dist_zero_right] using hzupper,
      by simpa only [mem_ball, dist_zero_right] using hqε⟩
  have hinner : productPoint C σ hSmooth p (z, q) default ∈
      divisorInnerOpen C σ hSmooth p W :=
    productDisk_mem_frame_and_reset C σ hSmooth p a v ε hε hmem (z, q) hw
  have hz0 : z ≠ 0 := by
    intro hz
    simp only [hz, norm_zero] at hzlower
    linarith
  have hzq : z - q ≠ 0 := by
    intro he
    have hn : ‖z‖ = ‖q‖ := congrArg norm (sub_eq_zero.mp he)
    linarith
  obtain ⟨Q, hQ⟩ := productPoint_exists_divisorOuterPoint C σ hSmooth p W τ hτ hH
    (z, q) hinner (hdom hw).1.1 (hdom hw).1.2 hz0 hzq
  refine ⟨Q, hQ, ?_⟩
  exact (divisorLogCocycle_exp C σ hSmooth p ε hε hsub hq hzlower.le).trans
    (movingDivisorTransition_pointEvaluation C σ hSmooth p a v τ hτ hinc
      (z, q) ⟨(hdom hw).1.1, (hdom hw).1.2⟩ Q.val hQ).symm

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
