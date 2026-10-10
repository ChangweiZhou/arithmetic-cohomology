module

public import RequestProject.Archimedean.ComplexFibreAreaScalingGraphTransport

/-!
# M2: exact domain and action of the original closed dbar under area scaling

The preceding module transports the LITERAL closed Hilbert graph of the
original densely defined dbar under the already proved completed unitary.
Here we derive the operator-theoretic consequences without any supplied
eigenvalue comparison or spectral-scaling hypothesis:

  x ∈ dom(T_A) iff U_c(x) ∈ dom(T_{cA}),
  T_{cA}(U_c x) = c^(-1/2) T_A(x).

These are equalities on the ACTUAL original unbounded operators, not just
on smooth sections. The remaining step to M2 is transporting the actual
adjoints and the domain-exact Laplacian product T* T.

DRAFT until the focused Lean 4.28 kernel/axiom gates succeed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance areaScaleClosedDbarPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A1 H
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "alpha" => (Real.sqrt c : ℂ)⁻¹

/-- The normalization scalar is nonzero because the actual density
scaling is positive. -/
theorem complexFibreAreaScaleAlpha_ne_zero (c0 : ℝ) (hc0 : 0 < c0) :
    (Real.sqrt c0 : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc0).ne')

/-- Actual closed graph membership gives both directions of the original
unbounded Dolbeault DOMAIN transport. No domain hypothesis is supplied. -/
theorem complexFibreIntegratedDbarOperator_domain_areaScale_iff (x : E0) :
    x ∈ (T0).domain ↔ U x ∈ (T1).domain := by
  constructor
  · intro hx
    have h0 : (x, T0 ⟨x, hx⟩) ∈ (T0).graph :=
      LinearPMap.mem_graph T0 ⟨x, hx⟩
    have h1 : (U x, alpha • T0 ⟨x, hx⟩) ∈ (T1).graph :=
      (complexFibreIntegratedDbarOperator_graph_areaScale_iff
        C σ hSmooth L P A H c hc x (T0 ⟨x, hx⟩)).mp h0
    obtain ⟨z, hz, _⟩ := (LinearPMap.mem_graph_iff T1).mp h1
    change (z : E1) = U x at hz
    exact hz ▸ z.property
  · intro hx
    let z : (T1).domain := ⟨U x, hx⟩
    let y : F := alpha⁻¹ • T1 z
    have hscale : alpha • y = T1 z := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀
        (complexFibreAreaScaleAlpha_ne_zero c hc), one_smul]
    have h1 : (U x, alpha • y) ∈ (T1).graph := by
      rw [hscale]
      exact LinearPMap.mem_graph T1 z
    have h0 : (x, y) ∈ (T0).graph :=
      (complexFibreIntegratedDbarOperator_graph_areaScale_iff
        C σ hSmooth L P A H c hc x y).mpr h1
    obtain ⟨w, hw, _⟩ := (LinearPMap.mem_graph_iff T0).mp h0
    change (w : E0) = x at hw
    exact hw ▸ w.property

/-- The original closed operator intertwines with the true completed
unitary with factor c^(-1/2), on ALL domain elements (not just smooth). -/
theorem complexFibreIntegratedDbarOperator_areaScale_apply
    (x : E0) (hx : x ∈ (T0).domain) :
    T1 ⟨U x,
       (complexFibreIntegratedDbarOperator_domain_areaScale_iff
         C σ hSmooth L P A H c hc x).mp hx⟩ =
      alpha • T0 ⟨x, hx⟩ := by
  have h0 : (x, T0 ⟨x, hx⟩) ∈ (T0).graph :=
    LinearPMap.mem_graph T0 ⟨x, hx⟩
  have h1 : (U x, alpha • T0 ⟨x, hx⟩) ∈ (T1).graph :=
    (complexFibreIntegratedDbarOperator_graph_areaScale_iff
      C σ hSmooth L P A H c hc x (T0 ⟨x, hx⟩)).mp h0
  obtain ⟨z, hz, he⟩ := (LinearPMap.mem_graph_iff T1).mp h1
  have hzeq : z = ⟨U x,
      (complexFibreIntegratedDbarOperator_domain_areaScale_iff
        C σ hSmooth L P A H c hc x).mp hx⟩ :=
    Subtype.ext hz
  rwa [hzeq] at he

end ArithCoh.Archimedean
