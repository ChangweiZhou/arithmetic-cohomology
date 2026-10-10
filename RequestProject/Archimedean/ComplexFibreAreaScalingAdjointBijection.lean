module

public import RequestProject.Archimedean.ComplexFibreAreaScalingAdjointForward

/-!
# M2: bidirectional original Hilbert adjoint transport under density scaling

The original complex L² degree-zero Hilbert spaces are related by the
proved unitary U_c. The domain/action of the actual closed original dbar
has been transported by the exact closed-graph argument.

This file proves the REVERSE Riesz adjoint comparison using the original
operator's actual dense domain. Together with the forward comparison,
it yields equality of the true adjoint domains and their complete action,
not an assumed formal or smooth adjoint relation.

Expected operator identities:
  dom(T_{cA}*) = dom(T_A*) as submodules of the *same* form L²;
  T_{cA}* y = c^(-1/2) U_c T_A* y.

No eigenvalue assumption or Quillen/Bott-Chern input is present.
DRAFT until a focused Lean kernel and standard-axiom check passes.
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

local instance areaScaleAdjointBijectionPointTopology :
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

/-- Reverse transport of the ORIGINAL unbounded Hilbert adjoint from
the scaled area density to the old area density. This uses the Riesz
characterization, not the assertion we are trying to prove. -/
theorem complexFibreIntegratedDbarAdjoint_areaScale_reverse
    (y : F) (hy1 : y ∈ (T1).adjoint.domain) :
    ∃ hy0 : y ∈ (T0).adjoint.domain,
      (T0).adjoint ⟨y, hy0⟩ =
        alpha⁻¹ • (U).symm ((T1).adjoint ⟨y, hy1⟩) := by
  let w : E1 := (T1).adjoint ⟨y, hy1⟩
  have hstar : (star (alpha⁻¹) : ℂ) = alpha⁻¹ := by
    simp [Complex.star_def]
  have hnonzero : alpha ≠ 0 :=
    complexFibreAreaScaleAlpha_ne_zero c hc
  have hinner :
      ∀ z : (T0).domain,
        ⟪alpha⁻¹ • (U).symm w, (z : E0)⟫_ℂ = ⟪y, T0 z⟫_ℂ := by
    intro z
    have hzscaled : U (z : E0) ∈ (T1).domain :=
      (complexFibreIntegratedDbarOperator_domain_areaScale_iff
        C σ hSmooth L P A H c hc (z : E0)).mp z.property
    let z1 : (T1).domain := ⟨U (z : E0), hzscaled⟩
    have hT :
        T1 z1 = alpha • T0 z :=
      complexFibreIntegratedDbarOperator_areaScale_apply
        C σ hSmooth L P A H c hc (z : E0) z.property
    have hformal :=
      LinearPMap.adjoint_isFormalAdjoint
        (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A1 H)
        ⟨y, hy1⟩ z1
    calc
      ⟪alpha⁻¹ • (U).symm w, (z : E0)⟫_ℂ =
          ⟪(U).symm (alpha⁻¹ • w), (z : E0)⟫_ℂ := by
            rw [((U).symm).map_smul]
      _ = ⟪alpha⁻¹ • w, U (z : E0)⟫_ℂ :=
        ((U).symm).inner_map_eq_flip (alpha⁻¹ • w) (z : E0)
      _ = (star (alpha⁻¹) : ℂ) * ⟪w, U (z : E0)⟫_ℂ :=
        inner_smul_left _ _ _
      _ = alpha⁻¹ * ⟪y, T1 z1⟫_ℂ := by
        rw [hstar, hformal]
      _ = alpha⁻¹ * ⟪y, alpha • T0 z⟫_ℂ := by rw [hT]
      _ = alpha⁻¹ * (alpha * ⟪y, T0 z⟫_ℂ) := by
        rw [inner_smul_right]
      _ = ⟪y, T0 z⟫_ℂ := by
        rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]
  have hy0 : y ∈ (T0).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := T0) y
      ⟨alpha⁻¹ • (U).symm w, hinner⟩
  refine ⟨hy0, ?_⟩
  exact LinearPMap.adjoint_apply_eq
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
    ⟨y, hy0⟩ hinner

/-- The *literal* original unbounded adjoints have the same domain in
the common degree-one form Hilbert space, independent of c>0. -/
theorem complexFibreIntegratedDbarAdjoint_areaScale_domain_iff (y : F) :
    y ∈ (T0).adjoint.domain ↔ y ∈ (T1).adjoint.domain := by
  constructor
  · intro hy
    exact (complexFibreIntegratedDbarAdjoint_areaScale_forward
      C σ hSmooth L P A H c hc y hy).choose
  · intro hy
    exact (complexFibreIntegratedDbarAdjoint_areaScale_reverse
      C σ hSmooth L P A H c hc y hy).choose

/-- Original Hilbert adjoint action, with all real scaling factors
and literal subtypes accounted for. -/
theorem complexFibreIntegratedDbarAdjoint_areaScale_apply
    (y : F) (hy : y ∈ (T0).adjoint.domain) :
    (T1).adjoint ⟨y,
      (complexFibreIntegratedDbarAdjoint_areaScale_domain_iff
        C σ hSmooth L P A H c hc y).mp hy⟩ =
      alpha • U ((T0).adjoint ⟨y, hy⟩) := by
  obtain ⟨hy1, he⟩ :=
    complexFibreIntegratedDbarAdjoint_areaScale_forward
      C σ hSmooth L P A H c hc y hy
  have hp : (⟨y, hy1⟩ : (T1).adjoint.domain) =
      ⟨y, (complexFibreIntegratedDbarAdjoint_areaScale_domain_iff
        C σ hSmooth L P A H c hc y).mp hy⟩ :=
    Subtype.ext rfl
  rwa [hp] at he

end ArithCoh.Archimedean
