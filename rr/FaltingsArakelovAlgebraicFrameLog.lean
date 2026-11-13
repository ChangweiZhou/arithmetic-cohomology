import FaltingsArakelovAdmissiblePoincareLelong
import RequestProject.Archimedean.ComplexFibreAlgebraicLineSheafEvaluation
import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartTest
import RequestProject.Archimedean.ComplexFibreSmoothPointCutoff
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # Shared: `log ‖algebraic local frame‖` is `log |holomorphic|`, harmonic where it does not vanish

This file is shared between workers; each block below is a separate section.

## Section `FrameLogChart` (M5b-close worker)

Canonical chart `Φ_y = arakelovGreenPoleChart y` at a complex point `y`.

* `arakelovFrameLog_contDiffAt`, `arakelovFrameLog_laplacian_eq_zero`: for `g` holomorphic and
  nonvanishing at `z`, `w ↦ log ‖g w‖` (as a complex-valued function) is smooth at `z` and has
  vanishing Euclidean Laplacian there (Mathlib `AnalyticAt.harmonicAt_log_norm`).
* `arakelovChartSmoothExtension`: a function `h` smooth on an open `T ∋ Φ_y(y)` of the chart
  target is, near `y`, a global smooth scalar `H` (`H = h ∘ Φ_y` near `y`, real if `h` is) with
  `Δ_F H = -(2π A)⁻¹ Δ_E h ∘ Φ_y` near `y` (chart cutoff, `complexFibreCanonicalScalarChartTest`).
* `arakelovChartLogNorm_harmonicExtension`: for `g` holomorphic and nonvanishing on `T`, a real
  smooth `H` with `H = log ‖g ∘ Φ_y‖` and `Δ_F H = 0` near `y`.
* `arakelovStructureSection_chartCoefficient_analyticOnNhd` and `_apply`: a regular function `T`
  on an open `V` of the complex fibre, read through the canonical unit frame, is holomorphic in
  the chart `Φ_y` (the existing `complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd`), with
  values `sectionEvaluation` of `T` at the points.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Projective
open scoped Classical Topology ContDiff Distributions

namespace ArithCoh.Faltings.RR

/-! ## Section `FrameLogChart` (M5b-close worker) -/

section FrameLogChart

/-- `log ‖g‖` (complex-valued) is smooth where `g` is holomorphic and nonvanishing. -/
theorem arakelovFrameLog_contDiffAt {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hz : g z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => ((Real.log ‖g w‖ : ℝ) : ℂ)) z := by
  have h1 : ContDiffAt ℝ ∞ g z := (hg.contDiffAt (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun w => ‖g w‖) z := h1.norm ℝ hz
  have h3 : ContDiffAt ℝ ∞ (fun w => Real.log ‖g w‖) z := h2.log (norm_ne_zero_iff.mpr hz)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z h3

/-- `log ‖g‖` is harmonic where `g` is holomorphic and nonvanishing. -/
theorem arakelovFrameLog_laplacian_eq_zero {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hz : g z ≠ 0) :
    localEuclideanLaplacian (fun w => ((Real.log ‖g w‖ : ℝ) : ℂ)) z = 0 := by
  have h := (hg.harmonicAt_log_norm hz).comp_CLM Complex.ofRealCLM
  rw [chartClassical_laplacian_eq_mathlib]
  exact h.2.self_of_nhds

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovFrameLogTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-- **Smooth extension from a chart neighbourhood.** -/
theorem arakelovChartSmoothExtension (y : Pt) (T : Set ℂ) (hT : IsOpen T)
    (hTt : T ⊆ (arakelovGreenPoleChart C σ hSmooth y).target)
    (hyT : arakelovGreenPoleChart C σ hSmooth y y ∈ T) (h : ℂ → ℂ)
    (hh : ∀ z ∈ T, ContDiffAt ℝ ∞ h z) :
    ∃ (H : Sm) (W : Set Pt), IsOpen W ∧ y ∈ W ∧
      W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
      (∀ q ∈ W, arakelovGreenPoleChart C σ hSmooth y q ∈ T) ∧
      ((∀ z, (h z).im = 0) → ∀ q, (H.val q).im = 0) ∧
      (∀ q ∈ W, H.val q = h (arakelovGreenPoleChart C σ hSmooth y q)) ∧
      ∀ q ∈ W, (LF H).val q =
        -(2 * (Real.pi : ℂ) * (A.weight (complexFibreCanonicalUnitFrameChart C σ y)
          (arakelovGreenPoleChart C σ hSmooth y q) : ℂ))⁻¹ *
          localEuclideanLaplacian h (arakelovGreenPoleChart C σ hSmooth y q) := by
  let j := complexFibreCanonicalUnitFrameChart C σ y
  let Φ := complexFibreLineFrameChart C σ hSmooth O j
  change T ⊆ Φ.target at hTt
  change Φ y ∈ T at hyT
  let V : Opens ℂ := ⟨T, hT⟩
  have ha : Φ y ∈ V := hyT
  let t₀ := chartLogCutoff V (Φ y) ha
  let ψf : ℂ → ℂ := fun z => t₀ z * h z
  have hψs : ContDiff ℝ ∞ ψf := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (t₀ : ℂ → ℂ)
    · exact (t₀.contDiff.contDiffAt).mul (hh z (t₀.tsupport_subset hz))
    · have h0 : (t₀ : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with w hw
      change t₀ w * h w = 0
      rw [show t₀ w = 0 from hw, zero_mul]
  have hψsupp : tsupport ψf ⊆ tsupport (t₀ : ℂ → ℂ) := tsupport_mul_subset_left
  let Ω := complexFibreLineFrameTarget C σ hSmooth O j
  let ψ : 𝓓(Ω, ℂ) :=
    { toFun := ψf
      contDiff' := hψs
      hasCompactSupport' := t₀.hasCompactSupport.mul_right
      tsupport_subset' := fun z hz => hTt (t₀.tsupport_subset (hψsupp hz)) }
  let H := complexFibreCanonicalScalarChartTest C σ hSmooth y ψ
  have hHc : ∀ z ∈ Φ.target, H.val (Φ.symm z) = ψf z := fun z hz =>
    complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth y ψ z hz
  obtain ⟨N, hN1, hNo, haN⟩ := eventually_nhds_iff.mp
    (chartLogCutoff_eventuallyEq_one V (Φ y) ha)
  let N' := N ∩ T
  have hN'o : IsOpen N' := hNo.inter hT
  let W : Set Pt := Φ.source ∩ Φ ⁻¹' N'
  have hWo : IsOpen W := Φ.isOpen_inter_preimage hN'o
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
  have hψh : ∀ z ∈ N', ψf z = h z := fun z hz => by
    change t₀ z * h z = h z
    rw [show t₀ z = 1 from hN1 z hz.1, one_mul]
  refine ⟨H, W, hWo, ⟨hys, haN, hyT⟩, fun q hq => hq.1, fun q hq => hq.2.2, ?_, ?_, ?_⟩
  · intro hre q
    by_cases hq : q ∈ Φ.source
    · have := hHc (Φ q) (Φ.map_source hq)
      rw [Φ.left_inv hq] at this
      rw [this]
      change (t₀ (Φ q) * h (Φ q)).im = 0
      have hr : (t₀ (Φ q)).im = 0 := by
        apply Complex.conj_eq_iff_im.mp
        exact congrArg (fun u : 𝓓(V, ℂ) => u (Φ q)) (chartLogCutoff_conj_fixed V (Φ y) ha)
      rw [Complex.mul_im, hr, hre, mul_zero, zero_mul, add_zero]
    · have hz : H.val q = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hq
        (complexFibreCanonicalScalarChartTest_tsupport_subset_source C σ hSmooth y ψ h'))
      rw [hz, Complex.zero_im]
  · intro q hq
    have := hHc (Φ q) (Φ.map_source hq.1)
    rw [Φ.left_inv hq.1] at this
    rw [this, hψh _ hq.2]
  · intro q hq
    have hzt : Φ q ∈ Φ.target := Φ.map_source hq.1
    have hc := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A H j (Φ q) hzt
    change (LF H).val (Φ.symm (Φ q)) = _ at hc
    rw [Φ.left_inv hq.1] at hc
    rw [hc]
    congr 1
    apply chartClassical_laplacian_congr
    filter_upwards [(hN'o.inter Φ.open_target).mem_nhds ⟨hq.2, hzt⟩] with w hw
    change H.val (Φ.symm w) = h w
    rw [hHc w hw.2, hψh w hw.1]

/-- **`log ‖g‖` of a holomorphic nonvanishing chart function is, near `y`, a real smooth
`Δ_F`-harmonic scalar.** -/
theorem arakelovChartLogNorm_harmonicExtension (y : Pt) (T : Set ℂ) (hT : IsOpen T)
    (hTt : T ⊆ (arakelovGreenPoleChart C σ hSmooth y).target)
    (hyT : arakelovGreenPoleChart C σ hSmooth y y ∈ T) (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g T) (hg0 : ∀ z ∈ T, g z ≠ 0) :
    ∃ (H : Sm) (W : Set Pt), IsOpen W ∧ y ∈ W ∧
      W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
      (∀ q ∈ W, arakelovGreenPoleChart C σ hSmooth y q ∈ T) ∧
      (∀ q, (H.val q).im = 0) ∧
      (∀ q ∈ W, (H.val q).re = Real.log ‖g (arakelovGreenPoleChart C σ hSmooth y q)‖) ∧
      ∀ q ∈ W, (LF H).val q = 0 := by
  obtain ⟨H, W, hWo, hyW, hWs, hWT, hre, hval, hLF⟩ :=
    arakelovChartSmoothExtension C σ hSmooth A y T hT hTt hyT
      (fun w => ((Real.log ‖g w‖ : ℝ) : ℂ))
      (fun z hz => arakelovFrameLog_contDiffAt (hg z hz) (hg0 z hz))
  refine ⟨H, W, hWo, hyW, hWs, hWT, hre (fun z => Complex.ofReal_im _), fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [hval q hq, Complex.ofReal_re]
  · rw [hLF q hq, arakelovFrameLog_laplacian_eq_zero (hg _ (hWT q hq)) (hg0 _ (hWT q hq)),
      mul_zero]

/-- A regular function on an open `V` of the complex fibre, read through the canonical unit
frame, as a section of `complexLine O`. -/
def arakelovStructureSectionLine (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V)) :
    Γ(complexLine C σ O, V) :=
  ((complexFibreCanonicalUnitFrame C σ).e V le_top).symm T

/-- Its chart coefficient at the canonical chart of `y`. -/
def arakelovStructureSectionChartCoefficient (y : Pt) (V : (complexFibre C σ).Opens)
    (T : Γ(complexFibre C σ, V)) : ℂ → ℂ :=
  complexFibreOpenAlgebraicLineCoefficient C σ hSmooth O V
    (arakelovStructureSectionLine C σ V T) (complexFibreCanonicalUnitFrameChart C σ y)

/-- **The chart coefficient of a regular function is holomorphic.** -/
theorem arakelovStructureSection_chartCoefficient_analyticOnNhd (y : Pt)
    (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V)) :
    AnalyticOnNhd ℂ (arakelovStructureSectionChartCoefficient C σ hSmooth y V T)
      (complexFibreOpenLineFrameChart C σ hSmooth O (complexFibreAlgebraicOpenPreimage C σ V)
        (complexFibreCanonicalUnitFrameChart C σ y)).target :=
  complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd C σ hSmooth O V _ _

/-- **Its values are the section evaluations of the regular function.** -/
theorem arakelovStructureSection_chartCoefficient_apply (y : Pt)
    (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V)) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (complexFibreAlgebraicOpenPreimage C σ V) (complexFibreCanonicalUnitFrameChart C σ y)).target)
    (q : ComplexFibreAffinePoint C σ V)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ V q =
      (arakelovGreenPoleChart C σ hSmooth y).symm z) :
    arakelovStructureSectionChartCoefficient C σ hSmooth y V T z =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q T := by
  unfold arakelovStructureSectionChartCoefficient
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth O V _ _ z hz,
    complexOpenLineSectionAt_eq_evaluated C σ _ _ _ hz.2 hz.1.2 V le_rfl le_top q hq]
  have hres : resL (complexLine C σ O) (le_refl V) (arakelovStructureSectionLine C σ V T) =
      arakelovStructureSectionLine C σ V T := by
    simp only [resL]
    rw [show homOfLE (le_refl V) = 𝟙 V from rfl, op_id, (complexLine C σ O).presheaf.map_id]
    rfl
  rw [hres]
  unfold arakelovStructureSectionLine
  exact congrArg (AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q)
    (((complexFibreCanonicalUnitFrame C σ).e V le_top).apply_symm_apply T)

end FrameLogChart

end ArithCoh.Faltings.RR
