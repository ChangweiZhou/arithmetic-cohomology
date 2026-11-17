import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity
import RequestProject.Analysis.LaplacianHolomorphicComp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Zhang (1992), §§2–3: the curvature form of a smooth line metric

Let `h` be a smooth hermitian metric on a line bundle `L` over the complex
fibre `X_σ`, given on the branch as `ComplexFibreSmoothLineCoefficientMetric`:
in the frame chart `i` the frame has squared length `w_i(z) > 0`, and on
overlaps `w_i(z) = |c_{ji}(T z)|² w_j(T z)` with `T = φ_j ∘ φ_i⁻¹` holomorphic
and `c_{ji}` the holomorphic nonvanishing frame coefficient.

The first Chern form is `c₁(L, h) = −dd^c log w_i = −(4π)⁻¹ Δ log w_i dx ∧ dy`
in the chart `i` (with `dd^c = (i/2π) ∂∂̄ = (4π)⁻¹ Δ dx ∧ dy`). We define its
density `curvatureDensity h i z = −(4π)⁻¹ Δ(log w_i)(z)` and prove:

* `curvatureDensity_transition`: on overlaps
  `κ_i(z) = |T'(z)|² κ_j(T z)` — exactly the transformation law of an area
  density (`ComplexFibreSmoothAreaDensity.transition`). The proof uses the
  chain rule `Δ(f ∘ T) = |T'|² (Δ f) ∘ T` for holomorphic `T`
  (`laplacian_comp_holomorphic`, RequestProject/Analysis/LaplacianHolomorphicComp.lean)
  and the harmonicity of `log |c_{ji}|²` (Mathlib's
  `AnalyticAt.harmonicAt_log_norm`): the curvature does not depend on the
  frame.
* `curvatureDensity_smooth`: `κ_i` is smooth on the chart.
* **`areaDensityOfCurvature`**: if `c₁(L, h) > 0` and `d > 0`, then
  `A := c₁(L, h)/d` is a `ComplexFibreSmoothAreaDensity` (on the frame atlas
  of `L`). With `d = deg L` this is Zhang's choice `A = c₁(h)/deg` in the
  proof of Theorem 2.1; it closes the first analytic step left open in
  `zhang_theorem_2_1_jensen` (FaltingsInstances.lean), up to transporting the
  density from the frame atlas of `L` to that of `O_X` (both atlases consist
  of restrictions of the same global holomorphic charts; the transport is not
  done here).

The weak Green equation `dd^c g_A(·, q) = δ_q − μ_A` is not proved here; see
the module docstring of `Theorem21.lean` and the README for exactly what is
missing.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology Laplacian
open Filter Set

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Analysis
  InnerProductSpace

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance zhangCurvatureTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable {C σ hSmooth L}

/-- **The curvature density** `κ_i = −(4π)⁻¹ Δ log w_i` of a smooth line
metric in the frame chart `i`: `c₁(L, h) = κ_i dx ∧ dy`. -/
def curvatureDensity (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ :=
  -(4 * Real.pi)⁻¹ * Δ (fun y => Real.log (h.weight i y)) z

/-- The Laplacian of a smooth function on an open set is smooth there. -/
theorem contDiffOn_laplacian_of_isOpen {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun z => Δ f z) U := by
  have hD : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ 2 f U) U :=
    fun x hx => (hf x hx).iteratedFDerivWithin_right hU.uniqueDiffOn (le_of_eq rfl) hx
  have heq : EqOn (fun z => Δ f z)
      (fun z => iteratedFDerivWithin ℝ 2 f U z ![1, 1] +
        iteratedFDerivWithin ℝ 2 f U z ![Complex.I, Complex.I]) U := by
    intro z hz
    simp only
    rw [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDerivWithin_of_isOpen 2 hU hz]
  refine ContDiffOn.congr ?_ heq
  refine ContDiffOn.add ?_ ?_
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![1, 1]).contDiff.comp_contDiffOn hD
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ
      ![Complex.I, Complex.I]).contDiff.comp_contDiffOn hD

/-- **The curvature density is smooth** on the chart. -/
theorem curvatureDensity_smooth (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (curvatureDensity h i) (complexFibreLineFrameChart C σ hSmooth L i).target := by
  have hU := (complexFibreLineFrameChart C σ hSmooth L i).open_target
  have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (h.weight i y))
      (complexFibreLineFrameChart C σ hSmooth L i).target :=
    (h.smooth i).log fun z hz => (h.positive i z hz).ne'
  exact contDiffOn_const.mul (contDiffOn_laplacian_of_isOpen hU hlog)

/-- `log |c|²` of a holomorphic nonvanishing function is harmonic, so its
Laplacian vanishes. -/
theorem laplacian_log_normSq_eq_zero {c : ℂ → ℂ} {u : ℂ} (hc : AnalyticAt ℂ c u)
    (hc0 : c u ≠ 0) : Δ (fun y => Real.log (Complex.normSq (c y))) u = 0 := by
  have hharm := hc.harmonicAt_log_norm hc0
  have heq : (fun y => Real.log (Complex.normSq (c y))) =ᶠ[𝓝 u]
      (2 : ℝ) • fun y => Real.log ‖c y‖ := by
    filter_upwards [hc.continuousAt.eventually_ne hc0] with y hy
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  rw [(laplacian_congr_nhds heq).self_of_nhds, laplacian_smul _ hharm.1, hharm.2.self_of_nhds]
  simp

/-- **Frame independence of the curvature**: `κ_i(z) = |T'(z)|² κ_j(T z)` on
the overlap, `T = φ_j ∘ φ_i⁻¹`. -/
theorem curvatureDensity_transition (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    curvatureDensity h i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      curvatureDensity h j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  set φi := complexFibreLineFrameChart C σ hSmooth L i
  set φj := complexFibreLineFrameChart C σ hSmooth L j
  set T := φi.symm.trans φj with hT
  set c := complexFibreLineFrameCoefficient C σ hSmooth L j i
  -- `T z` lies in the source of the reverse transition
  have hz' : z ∈ φi.target ∧ φi.symm z ∈ φj.source := hz
  have hTz : T z ∈ (φj.symm.trans φi).source := by
    refine ⟨φj.map_source hz'.2, ?_⟩
    change φj.symm (φj (φi.symm z)) ∈ φi.source
    rw [φj.left_inv hz'.2]
    exact φi.map_target hz'.1
  have hTzj : T z ∈ φj.target := hTz.1
  have hcA : AnalyticAt ℂ c (T z) :=
    complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i (T z) hTz
  have hc0 : c (T z) ≠ 0 := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L j i _ hTz
  have hTA : AnalyticAt ℂ T z :=
    complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j z hz
  -- the logarithm of the transition law, near `z`
  set g : ℂ → ℝ := fun u => Real.log (Complex.normSq (c u)) + Real.log (h.weight j u)
  have hevent : (fun y => Real.log (h.weight i y)) =ᶠ[𝓝 z] g ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    have hy' : y ∈ φi.target ∧ φi.symm y ∈ φj.source := hy
    have hTy : T y ∈ (φj.symm.trans φi).source := by
      refine ⟨φj.map_source hy'.2, ?_⟩
      change φj.symm (φj (φi.symm y)) ∈ φi.source
      rw [φj.left_inv hy'.2]
      exact φi.map_target hy'.1
    rw [h.transition i j y hy]
    have h1 : Complex.normSq (c (T y)) ≠ 0 :=
      (Complex.normSq_pos.mpr
        (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L j i _ hTy)).ne'
    have h2 : h.weight j (T y) ≠ 0 := (h.positive j _ hTy.1).ne'
    change Real.log (Complex.normSq (c (T y)) * h.weight j (T y)) = g (T y)
    rw [Real.log_mul h1 h2]
  -- smoothness of `g` at `T z`
  have hcC : ContDiffAt ℝ 2 (fun u => Real.log (Complex.normSq (c u))) (T z) := by
    have hcs : ContDiffAt ℝ 2 c (T z) :=
      (hcA.contDiffAt (n := 2)).restrict_scalars ℝ
    have hns : ContDiffAt ℝ 2 (fun u => Complex.normSq (c u)) (T z) := by
      have : (fun u => Complex.normSq (c u)) = fun u => (c u).re * (c u).re + (c u).im * (c u).im := by
        funext u; rfl
      rw [this]
      have hre := (Complex.reCLM.contDiff.contDiffAt).comp (T z) hcs
      have him := (Complex.imCLM.contDiff.contDiffAt).comp (T z) hcs
      exact (hre.mul hre).add (him.mul him)
    exact hns.log (Complex.normSq_pos.mpr hc0).ne'
  have hwC : ContDiffAt ℝ 2 (fun u => Real.log (h.weight j u)) (T z) := by
    have hw := (h.smooth j).contDiffAt (φj.open_target.mem_nhds hTzj)
    exact (hw.log (h.positive j _ hTzj).ne').of_le (by norm_cast)
  have hgC : ContDiffAt ℝ 2 g (T z) := hcC.add hwC
  -- the computation
  unfold curvatureDensity
  rw [(laplacian_congr_nhds hevent).self_of_nhds, laplacian_comp_holomorphic hTA hgC]
  have hadd : Δ g (T z) = Δ (fun u => Real.log (Complex.normSq (c u))) (T z) +
      Δ (fun u => Real.log (h.weight j u)) (T z) := hcC.laplacian_add hwC
  rw [hadd, laplacian_log_normSq_eq_zero hcA hc0, zero_add, smul_eq_mul,
    Complex.normSq_eq_norm_sq]
  ring

/-- **The area density `A = c₁(L, h)/d`** of a positively curved smooth line
metric (`κ_i > 0` on every chart) and `d > 0`. With `d = deg L` this is
Zhang's `A = c₁(h)/deg`. -/
def areaDensityOfCurvature (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (d : ℝ) (hd : 0 < d)
    (hpos : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      0 < curvatureDensity h i z) :
    ComplexFibreSmoothAreaDensity C σ hSmooth L where
  weight i z := curvatureDensity h i z / d
  smooth i := (curvatureDensity_smooth h i).div_const d
  positive i z hz := div_pos (hpos i z hz) hd
  transition i j z hz := by
    rw [curvatureDensity_transition h i j z hz, mul_div_assoc]

theorem areaDensityOfCurvature_weight (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (d : ℝ) (hd : 0 < d)
    (hpos : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      0 < curvatureDensity h i z) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (areaDensityOfCurvature h d hd hpos).weight i z = curvatureDensity h i z / d := rfl

end ArithCoh.Zhang
