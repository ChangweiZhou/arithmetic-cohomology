module

public import RequestProject.Archimedean.ComplexFibreLogRegularPart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The original multiplicative fixed-pole Green function

Exponentiate minus the real part of the constructed normalized potential off
the prescribed original pole, and set its value at the pole to zero. The
actual logarithmic regular-part identity proves the local norm factorization,
a strictly positive regularized ratio limit, and continuity at the original
pole. The area is the given positive smooth area and preconnectedness is
explicit. No two-point symmetry or canonical-genus identification is asserted.
The four original analytic publication holds remain unchanged.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance multiplicativeGreenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
  (complexFibreCanonicalUnitFrameChart C σ q)
local notation "Ω" => complexFibreCutoffLogChartTarget C σ hSmooth q
local notation "a" => complexFibreCutoffLogChartPole C σ hSmooth q

/-- An actual real function on original points, with its pole value explicitly zero. -/
def complexFibreMultiplicativeGreen (p : ComplexRationalPoint C σ) : ℝ := by
  classical
  exact if p = q then 0 else
    Real.exp (-(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p).re)

theorem complexFibreMultiplicativeGreen_pole :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q q = 0 := by
  rw [complexFibreMultiplicativeGreen, if_pos rfl]

theorem complexFibreMultiplicativeGreen_apply_of_ne
    (p : ComplexRationalPoint C σ) (hp : p ≠ q) :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p =
      Real.exp (-(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p).re) := by
  rw [complexFibreMultiplicativeGreen, if_neg hp]

/-- Strict positivity is proved at every original point other than the pole. -/
theorem complexFibreMultiplicativeGreen_pos
    (p : ComplexRationalPoint C σ) (hp : p ≠ q) :
    0 < complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p := by
  rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q p hp]
  exact Real.exp_pos _

theorem complexFibreMultiplicativeGreen_nonneg (p : ComplexRationalPoint C σ) :
    0 ≤ complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p := by
  by_cases hp : p = q
  · subst p
    simpa only [complexFibreMultiplicativeGreen_pole] using (le_refl (0 : ℝ))
  · exact (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected q p hp).le

/-- The exact local norm factorization holds on a whole neighborhood, including the pole. -/
theorem complexFibreMultiplicativeGreen_chart_eventuallyEq :
    (fun z : ℂ => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q ((φ).symm z)) =ᶠ[𝓝 a]
      fun z => ‖z - a‖ * Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)).re) := by
  have ha : a ∈ Ω := complexFibreCutoffLogChartPole_mem C σ hSmooth q
  have ht : ∀ᶠ z in 𝓝 a, z ∈ Ω := (Ω).isOpen.mem_nhds ha
  have hi : (φ).symm a = q :=
    (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q))
  filter_upwards [ht, complexFibreNormalizedLogPotential_add_log_eventuallyEq
    C σ hSmooth P A hConnected q] with z hz he
  by_cases hza : z = a
  · subst z
    rw [hi, complexFibreMultiplicativeGreen_pole, sub_self, norm_zero, zero_mul]
  · have hp : (φ).symm z ≠ q := by
      intro h
      have heq := congrArg (φ) h
      rw [(φ).right_inv hz] at heq
      exact hza heq
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, chartLogNormAt, chartLogNorm, Complex.ofReal_re] at hr
    have hu : -(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z)).re =
        Real.log ‖z - a‖ +
          (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)).re) := by
      linarith
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q _ hp,
      hu, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hza))]

/-- Dividing by the actual chart distance removes precisely the first-order zero. -/
theorem complexFibreMultiplicativeGreen_ratio_eventuallyEq :
    (fun z : ℂ => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q ((φ).symm z) /
      ‖z - a‖) =ᶠ[𝓝[≠] a]
      fun z => Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)).re) := by
  filter_upwards [(complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A hConnected q).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
  change z ≠ a at hza
  rw [hz]
  exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))

/-- The actual regularized ratio tends to its explicit strictly positive value. -/
theorem complexFibreMultiplicativeGreen_ratio_limit :
    Tendsto
      (fun z : ℂ => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q ((φ).symm z) /
        ‖z - a‖) (𝓝[≠] a)
      (𝓝 (Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re))) := by
  have hi : (φ).symm a = q :=
    (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q))
  have hc : ContinuousAt
      (fun z : ℂ => Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)).re)) a :=
    Real.continuous_exp.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp
        (complexFibreLogRegularPart_chart_continuousAt C σ hSmooth P A hConnected q)).neg)
  have ht : Tendsto
      (fun z : ℂ => Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)).re))
      (𝓝[≠] a) (𝓝 (Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re))) := by
    simpa only [hi] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({a}ᶜ : Set ℂ)))
  exact Filter.Tendsto.congr'
    (complexFibreMultiplicativeGreen_ratio_eventuallyEq C σ hSmooth P A hConnected q).symm ht

theorem complexFibreMultiplicativeGreen_ratio_limit_pos :
    0 < Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re) :=
  Real.exp_pos _

/-- Continuity is on the original geometric carrier at the actual original pole. -/
theorem complexFibreMultiplicativeGreen_continuousAt_pole :
    ContinuousAt (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q) q := by
  have hq : q ∈ (φ).source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)
  have hs : ∀ᶠ p in 𝓝 q, p ∈ (φ).source := (φ).open_source.mem_nhds hq
  have he : (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q) =ᶠ[𝓝 q]
      fun p => ‖(φ) p - a‖ * Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p).re) := by
    filter_upwards [hs, ((φ).continuousAt hq).eventually
      (complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A hConnected q)] with p hp hh
    simpa only [(φ).left_inv hp] using hh
  have hc : ContinuousAt
      (fun p => ‖(φ) p - a‖ * Real.exp
        (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p).re)) q :=
    (((φ).continuousAt hq).sub continuousAt_const).norm.mul
      (Real.continuous_exp.continuousAt.comp
        ((Complex.continuous_re.comp
          (complexFibreLogRegularPart_continuous C σ hSmooth P A hConnected q)).continuousAt.neg))
  exact hc.congr_of_eventuallyEq he

end ArithCoh.Archimedean
