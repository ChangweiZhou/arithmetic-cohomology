module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingGraphTransport

/-! Exact domain and action transport for the original closed dbar under
constant line-metric rescaling. These are consequences of the proved actual
closed graph identity, not supplied intertwining hypotheses. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricClosedDbarPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A Hd
local notation "F0" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A Hd
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "V" => complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd

/-- Both directions of the literal closed dbar domain transport. -/
theorem complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff (x : E0) :
    x ∈ (T0).domain ↔ U x ∈ (T1).domain := by
  constructor
  · intro hx
    have h0 : (x, T0 ⟨x, hx⟩) ∈ (T0).graph := LinearPMap.mem_graph T0 ⟨x, hx⟩
    have h1 : (U x, V (T0 ⟨x, hx⟩)) ∈ (T1).graph :=
      (complexFibreIntegratedDbarOperator_graph_lineMetricScale_iff
        C σ hSmooth L P A H d hd x (T0 ⟨x, hx⟩)).mp h0
    obtain ⟨z, hz, _⟩ := (LinearPMap.mem_graph_iff T1).mp h1
    change (z : E1) = U x at hz
    exact hz ▸ z.property
  · intro hx
    let z : (T1).domain := ⟨U x, hx⟩
    let y : F0 := (V).symm (T1 z)
    have hVy : V y = T1 z := (V).apply_symm_apply _
    have h1 : (U x, V y) ∈ (T1).graph := by
      rw [hVy]
      exact LinearPMap.mem_graph T1 z
    have h0 : (x, y) ∈ (T0).graph :=
      (complexFibreIntegratedDbarOperator_graph_lineMetricScale_iff
        C σ hSmooth L P A H d hd x y).mpr h1
    obtain ⟨w, hw, _⟩ := (LinearPMap.mem_graph_iff T0).mp h0
    change (w : E0) = x at hw
    exact hw ▸ w.property

/-- The original closed derivative intertwines on every actual domain vector. -/
theorem complexFibreIntegratedDbarOperator_lineMetricScale_apply
    (x : E0) (hx : x ∈ (T0).domain) :
    T1 ⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mp hx⟩ = V (T0 ⟨x, hx⟩) := by
  have h0 : (x, T0 ⟨x, hx⟩) ∈ (T0).graph := LinearPMap.mem_graph T0 ⟨x, hx⟩
  have h1 : (U x, V (T0 ⟨x, hx⟩)) ∈ (T1).graph :=
    (complexFibreIntegratedDbarOperator_graph_lineMetricScale_iff
      C σ hSmooth L P A H d hd x (T0 ⟨x, hx⟩)).mp h0
  obtain ⟨z, hz, he⟩ := (LinearPMap.mem_graph_iff T1).mp h1
  have hzeq : z = ⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mp hx⟩ := Subtype.ext hz
  rwa [hzeq] at he

/-- Every new domain vector comes from the original domain under U, with
the actual derivative transported by V. This supplies adjoint test vectors. -/
theorem complexFibreLineMetricScale_closedDbar_on_invUnitary (z : (T1).domain) :
    ∃ x : (T0).domain, U (x : E0) = (z : E1) ∧ T1 z = V (T0 x) := by
  let x : E0 := (U).symm (z : E1)
  have hx1 : U x ∈ (T1).domain := by
    change U ((U).symm (z : E1)) ∈ (T1).domain
    rw [(U).apply_symm_apply]
    exact z.property
  have hx : x ∈ (T0).domain :=
    (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mpr hx1
  let x0 : (T0).domain := ⟨x, hx⟩
  have hz : z = (⟨U x, (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mp hx⟩ : (T1).domain) := by
    apply Subtype.ext
    exact ((U).apply_symm_apply (z : E1)).symm
  refine ⟨x0, (U).apply_symm_apply (z : E1), ?_⟩
  rw [hz]
  exact complexFibreIntegratedDbarOperator_lineMetricScale_apply C σ hSmooth L P A H d hd x hx

end ArithCoh.Archimedean
