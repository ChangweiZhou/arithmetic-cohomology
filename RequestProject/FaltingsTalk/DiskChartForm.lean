import RequestProject.FaltingsTalk.EmbeddedDisk
import RequestProject.FaltingsTalk.DiskJacobian

/-! # Faltings talk §3, M4b: holomorphic one-forms in an embedded-disk coordinate

For an embedded unit disk `ψ` (coordinate `u`), the transition to a frame chart `k` is
`diskTrans ψ k = φ_k ∘ ψ⁻¹`. A holomorphic one-form `ω` (coefficients `ω_k`) has the disk
coefficient `diskForm ψ ω u = ω_k(φ_k ψ⁻¹ u) · (φ_k ψ⁻¹)'(u)`, which does not depend on `k`
(`diskForm_eq`, by the transition law of `ω` and the chain rule). It is holomorphic on the unit
disk (`diskForm_differentiableOn`) and linear in `ω`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Idx" => ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ O
local notation "Forms" =>
  ComplexFibreUnitCorrectedHolomorphicOneForms C.toProjectiveFlatRelativeCurve σ hSmooth

local instance diskChartFormTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ

/-- The transition `φ_k ∘ ψ⁻¹` from the disk coordinate to the frame chart `k`. -/
abbrev diskTrans {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (k : Idx) :
    OpenPartialHomeomorph ℂ ℂ :=
  ψ.chart.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O k)

theorem diskTrans_source_subset {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (k : Idx) :
    (diskTrans ψ k).source ⊆ ball 0 1 := fun _ hu => by
  have : _ ∈ ψ.chart.target := hu.1
  rwa [ψ.target_eq] at this

theorem diskTrans_symm_apply {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (k : Idx) {u : ℂ}
    (hu : u ∈ (diskTrans ψ k).source) :
    (complexFibreLineFrameChart C0 σ hSmooth O k).symm (diskTrans ψ k u) = ψ.chart.symm u :=
  (complexFibreLineFrameChart C0 σ hSmooth O k).left_inv hu.2

theorem diskTrans_hasDerivAt {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (k : Idx) {u : ℂ}
    (hu : u ∈ (diskTrans ψ k).source) :
    HasDerivAt (diskTrans ψ k) (deriv (diskTrans ψ k) u) u :=
  ((ψ.holo_to k u hu).differentiableAt).hasDerivAt

/-- The canonical frame chart at `ψ⁻¹ u` contains it. -/
theorem diskTrans_canonical_mem {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) :
    u ∈ (diskTrans ψ (complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u))).source := by
  refine ⟨?_, complexFibreLineFrameChart_mem_source C0 σ hSmooth O
    (complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u))⟩
  change u ∈ ψ.chart.target
  rw [ψ.target_eq]
  exact hu

/-- The coefficient of the one-form `ω` in the disk coordinate. -/
def diskForm {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω : Forms) (u : ℂ) : ℂ :=
  ω.val (complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u))
      (diskTrans ψ (complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u)) u) *
    deriv (diskTrans ψ (complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u))) u

/-- **Chart independence**: the disk coefficient can be computed in any frame chart. -/
theorem diskForm_eq {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω : Forms) (k : Idx)
    {u : ℂ} (hu : u ∈ (diskTrans ψ k).source) :
    diskForm ψ ω u = ω.val k (diskTrans ψ k u) * deriv (diskTrans ψ k) u := by
  set j := complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u)
  have hj : u ∈ (diskTrans ψ j).source := diskTrans_canonical_mem ψ (diskTrans_source_subset ψ k hu)
  set T := (complexFibreLineFrameChart C0 σ hSmooth O j).symm.trans
    (complexFibreLineFrameChart C0 σ hSmooth O k)
  have hz : diskTrans ψ j u ∈ T.source := by
    refine ⟨(complexFibreLineFrameChart C0 σ hSmooth O j).map_source hj.2, ?_⟩
    change (complexFibreLineFrameChart C0 σ hSmooth O j).symm (diskTrans ψ j u) ∈
      (complexFibreLineFrameChart C0 σ hSmooth O k).source
    rw [diskTrans_symm_apply ψ j hj]
    exact hu.2
  have hev : ∀ v ∈ (diskTrans ψ j).source, diskTrans ψ k v = T (diskTrans ψ j v) := by
    intro v hv
    change _ = (complexFibreLineFrameChart C0 σ hSmooth O k)
      ((complexFibreLineFrameChart C0 σ hSmooth O j).symm (diskTrans ψ j v))
    rw [diskTrans_symm_apply ψ j hv]
    rfl
  have hevf : diskTrans ψ k =ᶠ[𝓝 u] T ∘ diskTrans ψ j :=
    eventually_of_mem ((diskTrans ψ j).open_source.mem_nhds hj) hev
  have hTd : DifferentiableAt ℂ T (diskTrans ψ j u) :=
    (complexFibreLineFrameChart_transition_analyticOnNhd C0 σ hSmooth O j k _ hz).differentiableAt
  have hjd : DifferentiableAt ℂ (diskTrans ψ j) u := (ψ.holo_to j u hj).differentiableAt
  rw [hevf.deriv_eq, deriv_comp u hTd hjd, hev u hj]
  unfold diskForm
  rw [(ω.property.2.1 j k _ hz)]
  ring

theorem diskForm_differentiableOn {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω : Forms) :
    DifferentiableOn ℂ (diskForm ψ ω) (ball 0 1) := by
  intro u hu
  set j := complexFibreCanonicalUnitFrameChart C0 σ (ψ.chart.symm u)
  have hj := diskTrans_canonical_mem ψ hu
  have hev : (fun v => ω.val j (diskTrans ψ j v) * deriv (diskTrans ψ j) v) =ᶠ[𝓝 u]
      diskForm ψ ω :=
    eventually_of_mem ((diskTrans ψ j).open_source.mem_nhds hj)
      (fun v hv => (diskForm_eq ψ ω j hv).symm)
  have hmem : diskTrans ψ j u ∈ (complexFibreLineFrameChart C0 σ hSmooth O j).target :=
    ((diskTrans ψ j).map_source hj).1
  have h1 : DifferentiableAt ℂ (fun v => ω.val j (diskTrans ψ j v)) u :=
    (ω.property.1 j _ hmem).differentiableAt.comp u (ψ.holo_to j u hj).differentiableAt
  have h2 : DifferentiableAt ℂ (deriv (diskTrans ψ j)) u :=
    (ψ.holo_to j u hj).deriv.differentiableAt
  exact ((h1.mul h2).congr_of_eventuallyEq hev.symm).differentiableWithinAt

theorem diskForm_add {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω ω' : Forms) (u : ℂ) :
    diskForm ψ (ω + ω') u = diskForm ψ ω u + diskForm ψ ω' u := by
  unfold diskForm
  rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, add_mul]

theorem diskForm_smul {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (c : ℂ) (ω : Forms) (u : ℂ) :
    diskForm ψ (c • ω) u = c * diskForm ψ ω u := by
  unfold diskForm
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Partition weights are continuous on `X_σ` (smooth in charts, supported in a chart). -/
theorem partitionWeight_continuous (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (k : P.frames) : Continuous (P.weight k) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ tsupport (P.weight k)
  · have hs := P.support k hp
    set φ := complexFibreLineFrameChart C0 σ hSmooth O k.val
    have hc : ContinuousAt (fun z => P.weight k (φ.symm z)) (φ p) :=
      (P.smooth k k.val).continuousOn.continuousAt (φ.open_target.mem_nhds (φ.map_source hs))
    refine (hc.comp (φ.continuousAt hs)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hs] with q hq
    simp only [Function.comp_apply, φ.left_inv hq]
  · exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hp)

end ArithCoh.FaltingsTalk
