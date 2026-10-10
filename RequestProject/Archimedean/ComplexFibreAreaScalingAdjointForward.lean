module

public import RequestProject.Archimedean.ComplexFibreAreaScalingClosedDbar

/-!
# M2: genuine adjoint transport, forward direction

From the proved original closed dbar domain/action scaling and the
actual completed degree-zero Hilbert unitary, we construct the
adjoint comparison directly using the Riesz definition of the
unbounded Hilbert adjoint in pinned Mathlib:

  y ∈ dom(T_A*) ⇒ y ∈ dom(T_{cA}*)
  T_{cA}* y = c^(-1/2) U_c(T_A* y).

This is an actual adjoint statement and uses the independently proved
closed graph and original densely defined operator. No spectral scaling,
heat trace or generic assumption that the adjoint transports is supplied.

For the full isometric eigenspace comparison the reverse direction and
the domain-exact T*T composition remain separate tasks.
DRAFT pending focused Lean kernel checking.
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

local instance areaScaleAdjointForwardPointTopology :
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

/-- The normalizing complex scalar is REAL: the proof uses only that
c>0, not any free choice of phase in a Quillen line. -/
theorem complexFibreAreaScaleAlpha_star :
    (star alpha : ℂ) = alpha := by
  simp [Complex.star_def]

/-- Actual scaled dbar acting on any unitary-transported original
domain vector, packaged with its exact unbounded domain witness. -/
theorem complexFibreAreaScale_closedDbar_on_invUnitary
    (z : (T1).domain) :
    ∃ x : (T0).domain,
      U (x : E0) = (z : E1) ∧
      T1 z = alpha • T0 x := by
  let x : E0 := U.symm (z : E1)
  have hxScaled : U x ∈ (T1).domain := by
    change U (U.symm (z : E1)) ∈ (T1).domain
    rw [U.apply_symm_apply]
    exact z.property
  have hx : x ∈ (T0).domain :=
    (complexFibreIntegratedDbarOperator_domain_areaScale_iff
      C σ hSmooth L P A H c hc x).mpr hxScaled
  let x0 : (T0).domain := ⟨x, hx⟩
  have hz :
      z = (⟨U x, (complexFibreIntegratedDbarOperator_domain_areaScale_iff
        C σ hSmooth L P A H c hc x).mp hx⟩ : (T1).domain) := by
    apply Subtype.ext
    exact (U.apply_symm_apply (z : E1)).symm
  refine ⟨x0, ?_, ?_⟩
  · exact U.apply_symm_apply (z : E1)
  · rw [hz]
    exact complexFibreIntegratedDbarOperator_areaScale_apply
      C σ hSmooth L P A H c hc x hx

/-- The original Hilbert-space adjoint under constant density rescaling.
Its genuine scaled domain and value are derived from the Riesz-continuity
definition, using the transported domain/action and the full isometry U.
No spectral scaling premise appears. -/
theorem complexFibreIntegratedDbarAdjoint_areaScale_forward
    (y : F) (hy : y ∈ (T0).adjoint.domain) :
    ∃ hy1 : y ∈ (T1).adjoint.domain,
      (T1).adjoint ⟨y, hy1⟩ =
        alpha • U ((T0).adjoint ⟨y, hy⟩) := by
  let w : E0 := (T0).adjoint ⟨y, hy⟩
  have hstar := complexFibreAreaScaleAlpha_star C σ hSmooth L P A H c hc
  have hinner :
      ∀ z : (T1).domain,
        ⟪alpha • U w, (z : E1)⟫_ℂ = ⟪y, T1 z⟫_ℂ := by
    intro z
    obtain ⟨x, hx, hT⟩ :=
      complexFibreAreaScale_closedDbar_on_invUnitary
        C σ hSmooth L P A H c hc z
    have hformal :=
      LinearPMap.adjoint_isFormalAdjoint
        (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
        ⟨y, hy⟩ x
    calc
      ⟪alpha • U w, (z : E1)⟫_ℂ =
          ⟪U (alpha • w), (z : E1)⟫_ℂ := by rw [U.map_smul]
      _ = ⟪alpha • w, U.symm (z : E1)⟫_ℂ :=
        U.inner_map_eq_flip (alpha • w) (z : E1)
      _ = ⟪alpha • w, (x : E0)⟫_ℂ := by rw [← hx, U.symm_apply_apply]
      _ = (star alpha : ℂ) * ⟪w, (x : E0)⟫_ℂ :=
        inner_smul_left _ _ _
      _ = alpha * ⟪y, T0 x⟫_ℂ := by
        rw [hstar, hformal]
      _ = ⟪y, alpha • T0 x⟫_ℂ :=
        (inner_smul_right _ _ _).symm
      _ = ⟪y, T1 z⟫_ℂ := by rw [hT]
  have hy1 : y ∈ (T1).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T1) y
      ⟨alpha • U w, hinner⟩
  refine ⟨hy1, ?_⟩
  exact LinearPMap.adjoint_apply_eq
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A1 H)
    ⟨y, hy1⟩ hinner

end ArithCoh.Archimedean
