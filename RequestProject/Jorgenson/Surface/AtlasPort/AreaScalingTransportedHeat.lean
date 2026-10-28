module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingTransportedResolventBasis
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

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean.AtlasPort
/-!
The conjugacy is first proved on completely generic Hilbert spaces. Keeping
the projective-curve geometry opaque at the proof-producing theorem avoids
kernel reduction through the large nested geometric L²/completion terms.
-/

/-- A genuine linear-isometric transport of a Hilbert basis conjugates its
bounded diagonal heat multiplier, with the SAME indexed nonnegative weights.
This is an abstract linear-analytic identity, not an eigenvalue-scaling axiom. -/
theorem hilbertBasisDiagonalHeat_conjugacy_of_unitary
    {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F)
    (ev : ι → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) (f : F) :
    hilbertBasisDiagonalHeat
      (HilbertBasis.ofRepr (U.symm.trans b.repr)) ev hev t f =
      U (hilbertBasisDiagonalHeat b ev hev t (U.symm f)) := by
  let bt : HilbertBasis ι ℂ F := HilbertBasis.ofRepr (U.symm.trans b.repr)
  change hilbertBasisDiagonalHeat bt ev hev t f =
    U (hilbertBasisDiagonalHeat b ev hev t (U.symm f))
  apply bt.repr.injective
  apply lp.ext
  funext i
  calc
    bt.repr (hilbertBasisDiagonalHeat bt ev hev t f) i =
        (Real.exp (-(t : ℝ) * ev i) : ℂ) * bt.repr f i :=
      hilbertBasisDiagonalHeat_repr bt ev hev t f i
    _ = (Real.exp (-(t : ℝ) * ev i) : ℂ) * b.repr (U.symm f) i := rfl
    _ = b.repr (hilbertBasisDiagonalHeat b ev hev t (U.symm f)) i :=
      (hilbertBasisDiagonalHeat_repr b ev hev t (U.symm f) i).symm
    _ = bt.repr (U (hilbertBasisDiagonalHeat b ev hev t (U.symm f))) i := by
      change b.repr (hilbertBasisDiagonalHeat b ev hev t (U.symm f)) i =
        b.repr (U.symm (U (hilbertBasisDiagonalHeat b ev hev t (U.symm f)))) i
      rw [U.symm_apply_apply]

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc
local notation "E0" => ComplexFibreLineL2 𝔛 P A H
local notation "E1" => ComplexFibreLineL2 𝔛 P A1 H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "U" => complexFibreLineL2AreaScaleUnitary 𝔛 P A H c hc
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  𝔛 P A H c hc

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
      𝔛 P A H c hc ev hev t f) i =
      (Real.exp (-(t : ℝ) * ev i) : ℂ) * (B).repr ((U).symm f) i := by
  exact hilbertBasisDiagonalHeat_repr BT ev hev t f i

/-- Literal heat conjugacy on the original completed Hilbert spaces.
The substantial proof lives at generic Hilbert-space level, so the
kernel need not unfold the concrete arithmetic-curve L² encodings.
No assumption about scaled geometric Laplacian eigenvalues is used. -/
theorem complexFibreAreaScaleTransportedDiagonalHeat_conjugacy_apply
    (ev : I → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) (f : E1) :
    complexFibreAreaScaleTransportedDiagonalHeat
      𝔛 P A H c hc ev hev t f =
      U (hilbertBasisDiagonalHeat B ev hev t ((U).symm f)) :=
  hilbertBasisDiagonalHeat_conjugacy_of_unitary B U ev hev t f

/-- In the original positive-spectrum indexing, this applies to the
already constructed *genuine* degree-zero resolvent eigenvalues. It is
still a diagonal multiplier identity, not a geometric Quillen statement. -/
theorem complexFibreAreaScaleTransportedOriginalHeat_conjugacy_apply
    (t : ℝ≥0) (f : E1) :
    complexFibreAreaScaleTransportedDiagonalHeat 𝔛 P A H c hc
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H)
      t f =
    U (hilbertBasisDiagonalHeat B
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H)
      t ((U).symm f)) :=
  complexFibreAreaScaleTransportedDiagonalHeat_conjugacy_apply
    𝔛 P A H c hc _ _ t f

end ArithCoh.Archimedean.AtlasPort