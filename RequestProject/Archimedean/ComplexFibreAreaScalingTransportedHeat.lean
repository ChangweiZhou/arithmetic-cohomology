module

public import RequestProject.Archimedean.ComplexFibreAreaScalingTransportedResolventBasis
public import RequestProject.Archimedean.HilbertBasisDiagonalHeat

/-!
# M2: conjugacy of genuine Hilbert-basis heat multipliers

This is a precise consequence of the ACTUAL geometric L² completion unitary
and the existing original compact-resolvent Hilbert basis. For any
nonnegative indexed eigenvalue function, the diagonal bounded heat operator
on the transported Hilbert basis is conjugate by U_c to the original
diagonal bounded heat operator.

The eigenvalue function on both sides is the SAME function. Therefore
the theorem does not independently prove that those labels are the
spectrum of T_(cA)* T_(cA), or that their geometric eigenvalues scale.
Those separate domain-exact claims are the content of M2's other gate.
The present proof uses neither an analytic semigroup-identification field
nor a Quillen / arithmetic RR hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance transportedHeatPointTopology :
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
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc

/-- The transported diagonal heat operator is built on the actual rescaled
L² space. This is only a bounded spectral multiplier, not a claimed
construction of the original geometric cA heat semigroup. -/
def complexFibreAreaScaleTransportedDiagonalHeat
    (ev : I → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) : E1 →L[ℂ] E1 :=
  hilbertBasisDiagonalHeat BT ev hev t

/-- Its actual coordinates are the old Hilbert-basis coordinates after the
true geometric inverse unitary, multiplied by the literal heat scalar. -/
theorem complexFibreAreaScaleTransportedDiagonalHeat_repr
    (ev : I → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) (f : E1) (i : I) :
    (BT).repr (complexFibreAreaScaleTransportedDiagonalHeat
      C σ hSmooth L P A H c hc ev hev t f) i =
      (Real.exp (-(t : ℝ) * ev i) : ℂ) * (B).repr ((U).symm f) i := by
  exact hilbertBasisDiagonalHeat_repr BT ev hev t f i

/-- Literal heat conjugacy on the original completed Hilbert spaces.
No assumption about the scaled geometric Laplacian eigenvalues is used. -/
theorem complexFibreAreaScaleTransportedDiagonalHeat_conjugacy_apply
    (ev : I → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) (f : E1) :
    complexFibreAreaScaleTransportedDiagonalHeat
      C σ hSmooth L P A H c hc ev hev t f =
      U (hilbertBasisDiagonalHeat B ev hev t ((U).symm f)) := by
  apply (BT).repr.injective
  apply lp.ext
  funext i
  calc
    (BT).repr (complexFibreAreaScaleTransportedDiagonalHeat
      C σ hSmooth L P A H c hc ev hev t f) i =
      (Real.exp (-(t : ℝ) * ev i) : ℂ) * (B).repr ((U).symm f) i :=
      complexFibreAreaScaleTransportedDiagonalHeat_repr
        C σ hSmooth L P A H c hc ev hev t f i
    _ = (B).repr (hilbertBasisDiagonalHeat B ev hev t ((U).symm f)) i :=
      (hilbertBasisDiagonalHeat_repr B ev hev t ((U).symm f) i).symm
    _ = (BT).repr
        (U (hilbertBasisDiagonalHeat B ev hev t ((U).symm f))) i := by
      change (B).repr (hilbertBasisDiagonalHeat B ev hev t ((U).symm f)) i =
        (B).repr ((U).symm
          (U (hilbertBasisDiagonalHeat B ev hev t ((U).symm f)))) i
      rw [(U).symm_apply_apply]

/-- In the original positive-spectrum indexing, this applies to the
already constructed *genuine* degree-zero resolvent eigenvalues. It is
still a diagonal multiplier identity, not a geometric Quillen statement. -/
theorem complexFibreAreaScaleTransportedOriginalHeat_conjugacy_apply
    (t : ℝ≥0) (f : E1) :
    complexFibreAreaScaleTransportedDiagonalHeat C σ hSmooth L P A H c hc
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H)
      t f =
    U (hilbertBasisDiagonalHeat B
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H)
      t ((U).symm f)) :=
  complexFibreAreaScaleTransportedDiagonalHeat_conjugacy_apply
    C σ hSmooth L P A H c hc _ _ t f

end ArithCoh.Archimedean
