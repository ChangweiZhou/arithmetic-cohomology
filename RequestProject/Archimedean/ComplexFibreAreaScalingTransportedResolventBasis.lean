module

public import RequestProject.Archimedean.ComplexFibreAreaScalingCompletionUnitary
public import RequestProject.Archimedean.ComplexFibreIntegratedResolventHilbertBasis

/-!
# M2: an explicit transported Hilbert basis of the actual scaled L² space

The existing geometric area-scaling map U_c is an actual completed Hilbert
unitary E_A ≃ E_(cA). The original compact-resolvent Hilbert basis B_A
is therefore transported to an orthonormal COMPLETE Hilbert basis U_c B_A
of E_(cA). The index set is the original one: no arbitrary matching of
two separately chosen spectral eigenbases is assumed.

This is a basis/representation theorem. It does NOT assert that the new
vectors are eigenvectors of the scaled Laplacian, or that eigenvalue
scaling, heat-trace, GAGA, Quillen, or DRR has been established.
Those claims must separately invoke the original unbounded-operator
domain-exact transport and then the analytic heat uniqueness theorem.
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

local instance transportedBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H

/-- A genuine complete Hilbert basis of the rescaled L² space, indexed by
the original resolvent eigenbasis labels and obtained from the actual
completed area-scaling unitary. No \`hscale\` spectral premise is involved. -/
def complexFibreAreaScaleTransportedResolventHilbertBasis :
    HilbertBasis I ℂ E1 :=
  HilbertBasis.ofRepr ((U).symm.trans (B).repr)

/-- Every basis vector is literally the image under the constructed
geometric unitary, rather than a new abstract vector of matching norm. -/
theorem complexFibreAreaScaleTransportedResolventHilbertBasis_apply
    (i : I) :
    complexFibreAreaScaleTransportedResolventHilbertBasis
      C σ hSmooth L P A H c hc i = U (B i) := by
  classical
  change (((U).symm.trans (B).repr).symm
      (lp.single 2 i (1 : ℂ))) = U (B i)
  simp only [LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
    HilbertBasis.repr_symm_single]

/-- The coordinate representation is precisely the old representation
after the inverse geometric unitary: no spectral-label matching needed. -/
theorem complexFibreAreaScaleTransportedResolventHilbertBasis_repr
    (z : E1) :
    (complexFibreAreaScaleTransportedResolventHilbertBasis
       C σ hSmooth L P A H c hc).repr z =
      (B).repr ((U).symm z) := rfl

/-- The transported vectors remain an orthonormal family in the literal
scaled Hilbert-space inner product. -/
theorem complexFibreAreaScaleTransportedResolventHilbertBasis_orthonormal :
    Orthonormal ℂ
      (complexFibreAreaScaleTransportedResolventHilbertBasis
        C σ hSmooth L P A H c hc) :=
  (complexFibreAreaScaleTransportedResolventHilbertBasis
    C σ hSmooth L P A H c hc).orthonormal

/-- The geometric transported family spans densely in the actual
scaled completed L² space. This is not a modeled diagonal space. -/
theorem complexFibreAreaScaleTransportedResolventHilbertBasis_dense_span :
    (Submodule.span ℂ
      (Set.range (complexFibreAreaScaleTransportedResolventHilbertBasis
        C σ hSmooth L P A H c hc))).topologicalClosure = ⊤ :=
  (complexFibreAreaScaleTransportedResolventHilbertBasis
    C σ hSmooth L P A H c hc).dense_span

end ArithCoh.Archimedean
