module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingLaplacianEigen
public import RequestProject.Archimedean.ComplexFibreIntegratedResolventHilbertBasis

/-! The actual normalized section unitary transports the complete original
resolvent Hilbert basis to a complete Hilbert basis for the rescaled line
metric. The proved original Laplacian transport places every transported
vector in the actual target resolvent eigenspace, with unchanged eigenvalue.
No comparison of independently chosen basis index sets is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricResolventBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A Hd
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H

/-- An actual complete Hilbert basis in the target metric Hilbert space. -/
def complexFibreLineMetricScaleTransportedResolventHilbertBasis : HilbertBasis I ℂ E1 :=
  HilbertBasis.ofRepr ((U).symm.trans (B).repr)

local notation "BT" => complexFibreLineMetricScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H d hd

/-- Its vectors are precisely the images under the constructed completion unitary. -/
theorem complexFibreLineMetricScaleTransportedResolventHilbertBasis_apply (i : I) :
    BT i = U (B i) := by
  classical
  change (((U).symm.trans (B).repr).symm (lp.single 2 i (1 : ℂ))) = U (B i)
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, HilbertBasis.repr_symm_single]

theorem complexFibreLineMetricScaleTransportedResolventHilbertBasis_repr (z : E1) :
    (BT).repr z = (B).repr ((U).symm z) := rfl

theorem complexFibreLineMetricScaleTransportedResolventHilbertBasis_dense_span :
    (Submodule.span ℂ (Set.range BT)).topologicalClosure = ⊤ := (BT).dense_span

/-- Every transported basis vector satisfies the original target unbounded
Laplacian equation with the unchanged actual source eigenvalue. -/
theorem complexFibreLineMetricScaleTransportedBasis_mem_originalLaplacian (i : I) :
    BT i ∈ complexFibreIntegratedWeakLaplacianEigenspace
      C σ hSmooth L P A Hd ((ev i : ℝ) : ℂ) := by
  rw [complexFibreLineMetricScaleTransportedResolventHilbertBasis_apply]
  apply complexFibreIntegratedWeakLaplacianEigen_lineMetricScale_forward
    C σ hSmooth L P A H d hd ((ev i : ℝ) : ℂ) (B i)
  exact ((complexFibreIntegratedWeakLaplacianEigenvector_iff
    C σ hSmooth L P A H ((ev i : ℝ) : ℂ) (B i)).mp
      (complexFibreIntegratedResolventHilbertBasis_laplacian
        C σ hSmooth L P A H i)).2

/-- The independently constructed target compact resolvent has the transported
basis vectors as genuine eigenvectors. The resolvent shift is proved nonzero
from the actual nonnegative Laplacian eigenvalue. -/
theorem complexFibreLineMetricScaleTransportedBasis_mem_originalResolvent (i : I) :
    BT i ∈ complexFibreIntegratedResolventEigenspace
      C σ hSmooth L P A Hd ((1 + ((ev i : ℝ) : ℂ))⁻¹) := by
  have hpos : 0 < (1 : ℝ) + ev i :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A H i)
  have hshift : (1 : ℂ) + ((ev i : ℝ) : ℂ) ≠ 0 := by
    have hz : (((1 : ℝ) + ev i : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hz
  rw [← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
    C σ hSmooth L P A Hd ((ev i : ℝ) : ℂ) hshift]
  exact complexFibreLineMetricScaleTransportedBasis_mem_originalLaplacian
    C σ hSmooth L P A H d hd i

end ArithCoh.Archimedean
