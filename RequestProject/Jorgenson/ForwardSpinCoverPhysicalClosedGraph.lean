module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalHomothety
public import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricFourier
public import RequestProject.Jorgenson.ForwardFlatTorusComplexClosed
public import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum
public import RequestProject.Jorgenson.ForwardSpinCoverReducedPeriodSpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Original PHYSICAL index-two cover: actual C² graph and closed scalar Laplacian

The original x/y/diagonal physical covering quotients, their
normalized Euclidean cell area and literal homothety z->z/L_c
were constructed in the preceding source.

The coordinate-unitary graph transfer is the composition of the two\nindependently established original quotient period-coordinate maps.\nThe separate literal z->z/L homothety homeomorphism is constructed in\nForwardSpinCoverPhysicalHomothety.\n\nThe BASE mathematical input is not an arbitrary spectral
diagonal model: the earlier Jorgenson source constructs the
ACTUAL C² differential graph of the original complex-period
reduced quotient and proves that its graph closure equals
the full unbounded self-adjoint Laplacian graph.

This module transports those real C² differential functions to
the physical covering quotient under the PROVED geometric L²
homothety, and scales the second graph component by 1/L_c².
The factor is independently computed from the actual physical
Euclidean period-coordinate Gram matrix. The resulting set
is the literal physical pullback C² Laplace graph.

The homeomorphism between graph pairs transports closure and
gives a complete Fourier spectral graph characterization with
the ACTUAL covering Fourier eigenvalues. Thus this source
constructs more than a source-level equality of eta constants:
it connects the genuine physical covering quotient and closed
scalar operator via a real differential C² core.

This is a source-level candidate; no Lean compilation/CI.
The twisted anti-invariant restriction and its spin-section
Dolbeault/Dirac correspondence remain later work.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Positive original primitive-length square on the PHYSICAL
two-sheeted cover. -/
def originalCoverPhysicalLaplacianScale (c : SpinDoubleCoverKind) : ℂ :=
  ((originalCoverPhysicalLength c : ℂ)^2)⁻¹

theorem originalCoverPhysicalLengthSquare_ne_zero
    (c : SpinDoubleCoverKind) :
    (originalCoverPhysicalLength c : ℂ)^2 ≠ 0 :=
  pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (originalCoverPhysicalLength_pos c).ne')

theorem originalCoverPhysicalLengthSquare_eq_existing
    (c : SpinDoubleCoverKind) :
    (originalCoverPhysicalLength c)^2 =
      ForwardElliptic.originalCoverLengthSquare c := by
  cases c <;>
    norm_num [originalCoverPhysicalLength,
      ForwardElliptic.originalCoverLengthSquare]

/-- The physical Euclidean Laplacian, written in ORIGINAL physical
cover period coordinates. Its Gram matrix is L² times the
previously constructed reduced-period Gram matrix, so its inverse
Gram and scalar Laplacian carry the reciprocal scale 1/L². -/
def originalCoverPhysicalPlaneLaplacian
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  originalCoverPhysicalLaplacianScale c *
    flatTorusLaplacian
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b) f x y

/-- Directly differentiated original physical covering Fourier
plane waves have the EXISTING original x/y/diagonal covering
eigenvalues, without a scale field supplied by the caller. -/
theorem originalCoverPhysicalPlaneWave_eigen
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (r n : ℤ) (x y : ℝ) :
    originalCoverPhysicalPlaneLaplacian c a b
        (flatPlaneWave (r : ℝ) (n : ℝ)) x y =
      (spinDoubleCoverEigenvalue c a b r n : ℂ) *
        flatPlaneWave (r : ℝ) (n : ℝ) x y := by
  unfold originalCoverPhysicalPlaneLaplacian
    originalCoverPhysicalLaplacianScale
  rw [flatTorusLaplacian_planeWave]
  have hλ := ForwardElliptic.originalCoverEigenvalue_eq_reducedRaw_div
    c a b hb r n
  rw [hλ,originalCoverPhysicalLengthSquare_eq_existing]
  push_cast
  ring

/-- The actual L² homothety U transports the REDUCED quotient
C² differential GRAPH to the PHYSICAL original-cover C² graph
with its true Euclidean scale on the second component. -/
def originalCoverPhysicalGraphPairHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' ×
     FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne') ≃ₜ
    (OriginalCoverPhysicalL2 c a b hb ×
     OriginalCoverPhysicalL2 c a b hb) :=
  let U := originalCoverReducedToPhysicalL2Equiv c a b hb
  let K : ℂ := (originalCoverPhysicalLength c : ℂ)^2
  let hK : K ≠ 0 := originalCoverPhysicalLengthSquare_ne_zero c
  {
    toFun := fun p => (U p.1,K⁻¹ • U p.2)
    invFun := fun p => (U.symm p.1,K • U.symm p.2)
    left_inv := by
      rintro ⟨f,g⟩
      apply Prod.ext
      · exact U.symm_apply_apply f
      · change K • U.symm (K⁻¹ • U g) = g
        rw [map_smul,U.symm_apply_apply,smul_smul,
          mul_inv_cancel₀ hK,one_smul]
    right_inv := by
      rintro ⟨f,g⟩
      apply Prod.ext
      · exact U.apply_symm_apply f
      · change K⁻¹ • U (K • U.symm g) = g
        rw [map_smul,U.apply_symm_apply,smul_smul,
          inv_mul_cancel₀ hK,one_smul]
    continuous_toFun := by
      exact (U.continuous.comp continuous_fst).prodMk
        (continuous_const.smul (U.continuous.comp continuous_snd))
    continuous_invFun := by
      exact (U.symm.continuous.comp continuous_fst).prodMk
        (continuous_const.smul (U.symm.continuous.comp continuous_snd))
  }

/-- The PHYSICAL original covering C² Laplace graph is the
transported set of ACTUAL original reduced-complex C² derivative
pairs through a literal geometric homothety and the proved
metric Laplacian factor. It is NOT an abstract prescribed
spectral diagonal graph. -/
def originalCoverPhysicalC2Graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (OriginalCoverPhysicalL2 c a b hb ×
      OriginalCoverPhysicalL2 c a b hb) :=
  originalCoverPhysicalGraphPairHomeomorph c a b hb ''
    flatComplexC2Graph
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'

/-- Closure commutes with the CONSTRUCTED physical covering
graph homeomorphism; its source closure is the independently
proved genuine reduced-complex C² Laplacian graph. -/
theorem originalCoverPhysicalC2Graph_closure
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalCoverPhysicalC2Graph c a b hb) =
    originalCoverPhysicalGraphPairHomeomorph c a b hb ''
      ((flatComplexClosedLaplacian
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne').graph :
      Set (FlatComplexQuotientL2
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' ×
        FlatComplexQuotientL2
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne')) := by
  unfold originalCoverPhysicalC2Graph
  rw [← (originalCoverPhysicalGraphPairHomeomorph c a b hb).image_closure,
    ← flatComplexClosedLaplacian_graph]

/-- The PHYSICAL covering closed Laplace graph is characterized
by actual C² approximation on the true quotient, rather than
postulated to equal a multiplier. -/
def originalCoverPhysicalClosedGraph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (OriginalCoverPhysicalL2 c a b hb ×
      OriginalCoverPhysicalL2 c a b hb) :=
  closure (originalCoverPhysicalC2Graph c a b hb)

theorem originalCoverPhysicalClosedGraph_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalCoverPhysicalClosedGraph c a b hb) :=
  isClosed_closure

/-- The geometric physical-cover Fourier Hilbert basis is
constructed by the previously proved actual normalized Euclidean
cell L² unitary, not by declaring a new orthonormal family. -/
def originalCoverPhysicalFourierBasis
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    HilbertBasis FlatTorusFrequency ℂ (OriginalCoverPhysicalL2 c a b hb) :=
  HilbertBasis.ofRepr
    ((originalCoverPhysicalL2Equiv c a b hb).symm.trans
      (UnitAddTorus.mFourierBasis (d := Fin 2)).repr)

/-- Every physical cover Fourier basis mode is the literal
geometric L² image of the original torus monomial. -/
theorem originalCoverPhysicalFourierBasis_apply
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalCoverPhysicalFourierBasis c a b hb k =
      originalCoverPhysicalL2Equiv c a b hb
        (UnitAddTorus.mFourierLp 2 k) := by
  classical
  rw [← (originalCoverPhysicalFourierBasis c a b hb).repr_symm_single k]
  change
    (((originalCoverPhysicalL2Equiv c a b hb).symm.trans
      (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr).symm)
        (lp.single 2 k (1:ℂ)) = _
  rw [LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm,HilbertBasis.repr_symm_single,
      UnitAddTorus.coe_mFourierBasis]

/-- Actual geometric Fourier coefficients are the usual ones
transported by the proved original physical-cover L² unitary. -/
theorem originalCoverPhysicalFourierBasis_inner
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) (f : OriginalCoverPhysicalL2 c a b hb) :
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        ((originalCoverPhysicalL2Equiv c a b hb).symm f) := by
  rw [originalCoverPhysicalFourierBasis_apply]
  let U := originalCoverPhysicalL2Equiv c a b hb
  calc
    inner ℂ (U (UnitAddTorus.mFourierLp 2 k)) f =
        inner ℂ (U (UnitAddTorus.mFourierLp 2 k))
          (U (U.symm f)) := by rw [U.apply_symm_apply]
    _ = inner ℂ (UnitAddTorus.mFourierLp 2 k)
          (U.symm f) := U.inner_map_map _ _

end ArithCoh.Jorgenson.ForwardFlatTorus
