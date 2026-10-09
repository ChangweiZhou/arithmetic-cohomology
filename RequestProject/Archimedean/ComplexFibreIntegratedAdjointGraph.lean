module

public import RequestProject.Archimedean.ComplexFibreIntegratedWeakAdjoint

/-!
# The genuine global adjoint in its Hilbert graph

This is the actual Mathlib adjoint of the proved dense original Dolbeault
operator. Closedness follows from that proved density. Its graph projections
and norm are literal; compactness and finite kernel are subsequent geometric
theorems, not fields of this construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedAdjointGraphPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

abbrev ComplexFibreIntegratedAdjointGraphAmbient :=
  WithLp 2 (ComplexFibreFormL2 C σ hSmooth L P H × ComplexFibreLineL2 C σ hSmooth L P A H)

def complexFibreIntegratedAdjointGraph :
    Submodule ℂ (ComplexFibreIntegratedAdjointGraphAmbient C σ hSmooth L P A H) :=
  (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint.graph.comap
    (WithLp.linearEquiv 2 ℂ _).toLinearMap

theorem complexFibreIntegratedAdjointGraph_isClosed :
    IsClosed (complexFibreIntegratedAdjointGraph C σ hSmooth L P A H :
      Set (ComplexFibreIntegratedAdjointGraphAmbient C σ hSmooth L P A H)) :=
  (LinearPMap.adjoint_isClosed
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℂ
        (ComplexFibreFormL2 C σ hSmooth L P H)
        (ComplexFibreLineL2 C σ hSmooth L P A H)).continuous

instance : CompleteSpace (complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :=
  (complexFibreIntegratedAdjointGraph_isClosed C σ hSmooth L P A H).completeSpace_coe

def complexFibreIntegratedAdjointGraphInput :
    complexFibreIntegratedAdjointGraph C σ hSmooth L P A H →L[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P H :=
  (WithLp.fstL 2 ℂ _ _).comp (complexFibreIntegratedAdjointGraph C σ hSmooth L P A H).subtypeL

def complexFibreIntegratedAdjointGraphDerivative :
    complexFibreIntegratedAdjointGraph C σ hSmooth L P A H →L[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A H :=
  (WithLp.sndL 2 ℂ _ _).comp (complexFibreIntegratedAdjointGraph C σ hSmooth L P A H).subtypeL

theorem complexFibreIntegratedAdjointGraphInput_mem_domain
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :
    complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g ∈
      (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint.domain := by
  have hg := g.property
  change (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
    complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g) ∈
      (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint.graph at hg
  rw [LinearPMap.mem_graph_iff] at hg
  obtain ⟨x, hx, _⟩ := hg
  change (x : ComplexFibreFormL2 C σ hSmooth L P H) =
    complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g at hx
  rw [← hx]
  exact x.property

theorem complexFibreIntegratedAdjointGraphDerivative_eq
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :
    (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint
      ⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
        complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H g⟩ =
      complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g := by
  have hg := g.property
  change (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
    complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g) ∈
      (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint.graph at hg
  rw [LinearPMap.mem_graph_iff] at hg
  obtain ⟨x, hx, hv⟩ := hg
  have he : x = ⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
      complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H g⟩ := Subtype.ext hx
  rw [← he]
  exact hv

theorem complexFibreIntegratedAdjointGraphInput_injective :
    Function.Injective (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) := by
  intro g h he
  have he' :
      (⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g,
        complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H g⟩ :
        (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint.domain) =
      ⟨complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H h,
        complexFibreIntegratedAdjointGraphInput_mem_domain C σ hSmooth L P A H h⟩ := Subtype.ext he
  have hd := congrArg (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint he'
  rw [complexFibreIntegratedAdjointGraphDerivative_eq, complexFibreIntegratedAdjointGraphDerivative_eq] at hd
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext he hd

theorem complexFibreIntegratedAdjointGraph_norm_sq
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :
    ‖g‖ ^ 2 = ‖complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g‖ ^ 2 +
      ‖complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H g‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 g.val

end ArithCoh.Archimedean
