module

public import RequestProject.Jorgenson.Gluing.UniformGapIMSFibre

/-!
# The exterior gap by transplantation (T6, (i), R2: the reduction)

R2 asks for `δ_ext ‖ι χ_out u‖² ≤ q(χ_out u)` uniformly in `m`. The exterior piece `χ_out u` is
supported in the fibre exterior plus the two flat half-collars; it is transplanted to a closed
form `G` on the base side (e.g. the matched capped base, through the exterior transfer
`transferLin` of `ExteriorTransfer*`). Here the transplant principle on the completed graph:

* **`IMSCutoffs.exteriorGap_of_transplant`**: if `G` has a gap `δ ≥ 0` and for every smooth
  section `f` some `v` in the domain of `G` has `‖ι (1−b) f‖² ≤ ‖ι_G v‖²` and
  `q_G(v) ≤ q((1−b) f)`, then `δ ‖ι χ_out u‖² ≤ q(χ_out u)` for **every** `u` of the completed
  graph (density of smooth sections, closedness of the gap set, continuity of `χ_out`);
* **`fibreIMS_of_transplant`**: hence `FibreIMS … δ ε(τ)` on the flat-neck NS fibre.

The two remaining inputs, per `m`: the isometric transplant of exterior-supported sections
(`transferLin` with the flat collar metric matched on the base side) and a gap `δ` of the
receiving base form **independent of `m`**.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology Distributions
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Gluing.NeckTrace

namespace IMSCutoffs

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) {A : ComplexFibreSmoothAreaDensity 𝔛}
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) {j : 𝔛.ι} {ε : ℝ} (C : IMSCutoffs A j ε)
  {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] Bd) (hγ : Function.Surjective γ)
  {V' B' W' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

set_option maxHeartbeats 1000000 in
/-- **The exterior gap by transplantation.** -/
theorem exteriorGap_of_transplant (G : ClosedForm V' B' W') {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ v, δ * ‖G.ι v‖ ^ 2 ≤ G.q v v)
    (hT : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H, ∃ v : V',
      complexFibreIntegratedScalarEnergy 𝔛 P A H
          (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f)) ≤ ‖G.ι v‖ ^ 2 ∧
        G.q v v ≤ complexFibreIntegratedDbarEnergy 𝔛 P H
          (complexFibreLineEnergySectionEquiv 𝔛 P A H (C.imsOs P H f)))
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    δ * ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (C.χo P H u)‖ ^ 2 ≤
      (atlasClosedForm 𝔛 P A H γ hγ).q (C.χo P H u) (C.χo P H u) := by
  refine (realify_denseRange P (A := A) H).induction_on u
    ((isClosed_gapSet (atlasClosedForm 𝔛 P A H γ hγ) δ).preimage (C.χo P H).continuous)
    fun f => ?_
  rw [C.χo_up, atlasClosedForm_ι_ofSmooth, atlasClosedForm_q_ofSmooth]
  obtain ⟨v, hm, hq⟩ := hT f
  have := hG v
  have := mul_le_mul_of_nonneg_left hm hδ
  linarith

end IMSCutoffs

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)
  {V' B' W' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-- **`FibreIMS` from a transplant of the exterior pieces into a form with a gap.** -/
theorem fibreIMS_of_transplant (G : ClosedForm V' B' W') {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ v, δ * ‖G.ι v‖ ^ 2 ≤ G.q v v)
    (hT : ∀ f, ∃ v : V',
      complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ Pt _ _
            ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsOs Pt
              (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f)) ≤ ‖G.ι v‖ ^ 2 ∧
        G.q v v ≤ complexFibreIntegratedDbarEnergy _ Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (complexFibreLineEnergySectionEquiv _ Pt _ _
            ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsOs Pt
              (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f))) :
    FibreIMS B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ δ (nsEps τ) :=
  fibreIMS_holds B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ
    ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).exteriorGap_of_transplant Pt _ γ hγ G hδ hG hT)

end Fibre

end ArithCoh.Jorgenson.Gluing.UniformGap
