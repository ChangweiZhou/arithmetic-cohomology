module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointGraph
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Harmonic representatives for the actual weak L² cokernel

The kernel is the kernel of the second projection of the genuine Mathlib
adjoint graph. Its first projection identifies it with the orthogonal
complement of the actual global Dolbeault range. The inverse sends a form
`η` to the literal adjoint graph vector `(η, 0)`.

Closed range gives a unique such representative for every class in the weak
L² cokernel. These are weak L² statements; no smooth elliptic regularity or
comparison with sheaf cohomology is asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHarmonicOnePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "Gstar" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Jstar" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H
local notation "B" => LinearMap.range
  (ContinuousLinearMap.toLinearMap
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))

/-- The degree-one weak harmonic space is the actual adjoint graph kernel. -/
abbrev ComplexFibreIntegratedHarmonicOne := LinearMap.ker (Dstar).toLinearMap

/-- The genuine weak L² degree-one cokernel of the global Dolbeault operator. -/
abbrev ComplexFibreIntegratedWeakL2H1 := F ⧸ B

/-- The defining range is exactly the range of the genuine unbounded operator. -/
theorem complexFibreIntegratedDbarOperator_linear_range_eq :
    LinearMap.range (T).toFun = B := by
  apply SetLike.coe_injective
  exact complexFibreIntegratedDbarOperator_range_eq_graphDerivative_range C σ hSmooth L P A H

/-- A zero-derivative graph vector belongs to the genuine adjoint graph exactly
when its input is orthogonal to the original Dolbeault range. -/
theorem complexFibreIntegratedAdjointGraph_zero_mem_iff (η : F) :
    WithLp.toLp 2 (η, (0 : E)) ∈ Gstar ↔ η ∈ Bᗮ := by
  change (η, (0 : E)) ∈ (T).adjoint.graph ↔ η ∈ Bᗮ
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H),
    Submodule.mem_adjoint_iff]
  simp only [inner_zero_right, sub_zero]
  constructor
  · intro h y hy
    obtain ⟨u, rfl⟩ := hy
    exact h _ _ (complexFibreIntegratedGlobalGraph_mem_dbarGraph C σ hSmooth L P A H u)
  · intro h a b hab
    rw [LinearPMap.mem_graph_iff] at hab
    obtain ⟨v, _, hv⟩ := hab
    exact h b ⟨complexFibreIntegratedDbarDomainGraphLift C σ hSmooth L P A H v, hv⟩

/-- The actual graph input sends every harmonic graph vector into the
orthogonal complement of the original range. -/
theorem complexFibreIntegratedHarmonicOne_input_mem_orthogonal
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    Jstar g.val ∈ Bᗮ := by
  apply (complexFibreIntegratedAdjointGraph_zero_mem_iff C σ hSmooth L P A H _).mp
  have hg := g.val.property
  have hz : Dstar g.val = 0 := g.property
  change (Jstar g.val, Dstar g.val) ∈ (T).adjoint.graph at hg
  change (Jstar g.val, (0 : E)) ∈ (T).adjoint.graph
  rwa [hz] at hg

/-- Input identifies the genuine adjoint kernel with the range orthogonal;
the inverse is literally the graph vector `(η, 0)`. -/
def complexFibreIntegratedHarmonicOneEquivOrthogonal :
    ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H ≃ₗ[ℂ] Bᗮ where
  toFun g := ⟨Jstar g.val,
    complexFibreIntegratedHarmonicOne_input_mem_orthogonal C σ hSmooth L P A H g⟩
  invFun η := ⟨⟨WithLp.toLp 2 (η.val, (0 : E)),
    (complexFibreIntegratedAdjointGraph_zero_mem_iff C σ hSmooth L P A H η.val).mpr
      η.property⟩, rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply complexFibreIntegratedAdjointGraphInput_injective C σ hSmooth L P A H
    rfl
  right_inv η := by
    apply Subtype.ext
    rfl
  map_add' g h := by
    apply Subtype.ext
    exact map_add Jstar g.val h.val
  map_smul' c g := by
    apply Subtype.ext
    exact map_smul Jstar c g.val

@[simp]
theorem complexFibreIntegratedHarmonicOneEquivOrthogonal_apply
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    (complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H g : F) =
      Jstar g.val := rfl

@[simp]
theorem complexFibreIntegratedHarmonicOneEquivOrthogonal_symm_input (η : Bᗮ) :
    Jstar ((complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H).symm
      η).val = η.val := rfl

/-- The proved closed original range admits an orthogonal complement. -/
theorem complexFibreIntegratedDbarRange_isCompl_orthogonal : IsCompl B Bᗮ := by
  have hclosed : IsClosed (B : Set F) :=
    complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H
  letI : CompleteSpace B := hclosed.completeSpace_coe
  exact Submodule.isCompl_orthogonal_of_hasOrthogonalProjection

/-- The genuine weak L² quotient is linearly equivalent to the range orthogonal. -/
def complexFibreIntegratedWeakL2H1EquivOrthogonal :
    ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H ≃ₗ[ℂ] Bᗮ :=
  (B).quotientEquivOfIsCompl Bᗮ
    (complexFibreIntegratedDbarRange_isCompl_orthogonal C σ hSmooth L P A H)

/-- Every weak L² degree-one class has a unique genuine adjoint-kernel representative. -/
def complexFibreIntegratedWeakL2H1EquivHarmonicOne :
    ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H ≃ₗ[ℂ]
      ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H :=
  (complexFibreIntegratedWeakL2H1EquivOrthogonal C σ hSmooth L P A H).trans
    (complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H).symm

/-- The inverse equivalence takes precisely the quotient class of the actual
adjoint graph input. -/
@[simp]
theorem complexFibreIntegratedWeakL2H1EquivHarmonicOne_symm_apply
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H).symm g =
      (B).mkQ (Jstar g.val) := rfl

/-- Existence and uniqueness in the literal weak quotient, with the actual
input of a vector in the actual adjoint kernel as representative. -/
theorem complexFibreIntegratedWeakL2H1_existsUnique_harmonic
    (q : ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H) :
    ∃! g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H,
      (B).mkQ (Jstar g.val) = q := by
  let e := complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H
  have he : ∀ g, e.symm g = (B).mkQ (Jstar g.val) := fun _ => rfl
  refine ⟨e q, (he _).symm.trans (e.symm_apply_apply q), ?_⟩
  intro g hg
  apply e.symm.injective
  exact ((he g).trans hg).trans (e.symm_apply_apply q).symm

end ArithCoh.Archimedean
