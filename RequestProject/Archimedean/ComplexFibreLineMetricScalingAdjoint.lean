module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingClosedDbar
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Actual Hilbert-adjoint transport under H ↦ d H. The Riesz characterization
and the original operators' proved dense domains derive both adjoint-domain
directions and the value identity T_dH* V = U T_H*. No formal-adjoint or
operator-conjugacy assumption is introduced. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricAdjointPointTopology :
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

/-- Forward transport is proved by testing against every actual new dbar
domain vector, using its inverse-unitary representative in the old domain. -/
theorem complexFibreIntegratedDbarAdjoint_lineMetricScale_forward
    (y : F0) (hy : y ∈ (T0).adjoint.domain) :
    ∃ hy1 : V y ∈ (T1).adjoint.domain,
      (T1).adjoint ⟨V y, hy1⟩ = U ((T0).adjoint ⟨y, hy⟩) := by
  let w : E0 := (T0).adjoint ⟨y, hy⟩
  have hinner : ∀ z : (T1).domain,
      ⟪U w, (z : E1)⟫_ℂ = ⟪V y, T1 z⟫_ℂ := by
    intro z
    obtain ⟨x, hx, hT⟩ :=
      complexFibreLineMetricScale_closedDbar_on_invUnitary C σ hSmooth L P A H d hd z
    have hformal := LinearPMap.adjoint_isFormalAdjoint
      (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H) ⟨y, hy⟩ x
    calc
      ⟪U w, (z : E1)⟫_ℂ = ⟪w, (x : E0)⟫_ℂ := by rw [← hx, (U).inner_map_map]
      _ = ⟪y, T0 x⟫_ℂ := hformal
      _ = ⟪V y, V (T0 x)⟫_ℂ := ((V).inner_map_map y (T0 x)).symm
      _ = ⟪V y, T1 z⟫_ℂ := by rw [hT]
  have hy1 : V y ∈ (T1).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T1) (V y) ⟨U w, hinner⟩
  refine ⟨hy1, ?_⟩
  exact LinearPMap.adjoint_apply_eq
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A Hd) ⟨V y, hy1⟩ hinner

/-- The reverse Riesz argument proves that no adjoint domain vector is gained
after transport. Its witness is the inverse-unitary adjoint value. -/
theorem complexFibreIntegratedDbarAdjoint_lineMetricScale_reverse
    (y : F0) (hy1 : V y ∈ (T1).adjoint.domain) :
    ∃ hy0 : y ∈ (T0).adjoint.domain,
      (T0).adjoint ⟨y, hy0⟩ = (U).symm ((T1).adjoint ⟨V y, hy1⟩) := by
  let w : E1 := (T1).adjoint ⟨V y, hy1⟩
  have hinner : ∀ z : (T0).domain,
      ⟪(U).symm w, (z : E0)⟫_ℂ = ⟪y, T0 z⟫_ℂ := by
    intro z
    have hz1 : U (z : E0) ∈ (T1).domain :=
      (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd (z : E0)).mp z.property
    let z1 : (T1).domain := ⟨U (z : E0), hz1⟩
    have hT : T1 z1 = V (T0 z) :=
      complexFibreIntegratedDbarOperator_lineMetricScale_apply C σ hSmooth L P A H d hd
        (z : E0) z.property
    have hformal := LinearPMap.adjoint_isFormalAdjoint
      (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A Hd) ⟨V y, hy1⟩ z1
    calc
      ⟪(U).symm w, (z : E0)⟫_ℂ = ⟪w, U (z : E0)⟫_ℂ :=
        ((U).symm).inner_map_eq_flip w (z : E0)
      _ = ⟪V y, T1 z1⟫_ℂ := hformal
      _ = ⟪V y, V (T0 z)⟫_ℂ := by rw [hT]
      _ = ⟪y, T0 z⟫_ℂ := (V).inner_map_map y (T0 z)
  have hy0 : y ∈ (T0).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T0) y ⟨(U).symm w, hinner⟩
  refine ⟨hy0, ?_⟩
  exact LinearPMap.adjoint_apply_eq
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H) ⟨y, hy0⟩ hinner

/-- Exact adjoint-domain equivalence between the two original form completions. -/
theorem complexFibreIntegratedDbarAdjoint_domain_lineMetricScale_iff (y : F0) :
    y ∈ (T0).adjoint.domain ↔ V y ∈ (T1).adjoint.domain := by
  constructor
  · intro hy
    exact (complexFibreIntegratedDbarAdjoint_lineMetricScale_forward C σ hSmooth L P A H d hd y hy).choose
  · intro hy
    exact (complexFibreIntegratedDbarAdjoint_lineMetricScale_reverse C σ hSmooth L P A H d hd y hy).choose

/-- The literal original Hilbert adjoints intertwine on their entire domains. -/
theorem complexFibreIntegratedDbarAdjoint_lineMetricScale_apply
    (y : F0) (hy : y ∈ (T0).adjoint.domain) :
    (T1).adjoint ⟨V y, (complexFibreIntegratedDbarAdjoint_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd y).mp hy⟩ = U ((T0).adjoint ⟨y, hy⟩) := by
  obtain ⟨hy1, he⟩ :=
    complexFibreIntegratedDbarAdjoint_lineMetricScale_forward C σ hSmooth L P A H d hd y hy
  have hp : (⟨V y, hy1⟩ : (T1).adjoint.domain) =
      ⟨V y, (complexFibreIntegratedDbarAdjoint_domain_lineMetricScale_iff
        C σ hSmooth L P A H d hd y).mp hy⟩ := Subtype.ext rfl
  rwa [hp] at he

end ArithCoh.Archimedean
