module

public import RequestProject.Jorgenson.ForwardSpinAssociatedClosedDolbeaultAdjoint
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricModeCore
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Complex.Norm

/-!
# Jorgenson iteration 13 — true associated-sign Hilbert adjoint on genuine spin modes

The preceding source constructs a DENSELY DEFINED CLOSED
first-order operator D on the ORIGINAL associated sign-line
section Hilbert L², using the separately measured physical
double-cover isometry and genuine geometric C² derivative core.
Its standard unbounded Hilbert adjoint D† was then constructed
by Mathlib, not postulated as an unrelated Fourier multiplier.

To make the adjoint mathematically explicit, this file works with
the ORIGINAL deck-odd physical Fourier modes, which the previous
geometric source proves are actual differentiated physical
complex-quotient C² functions. Their images under the real
sign-section Hilbert unitary U are TRUE associated-sign
measurable-section Hilbert vectors

  spinMode_p = U (original physical odd Fourier basis mode p).

The old independent physical first-order scalar Fourier
coefficient theorem and U's preservation of the Hilbert
inner product give, for EVERY (f,g) in the CLOSED associated
dbar graph and for EVERY actual spin-odd mode p,

  inner(spinMode_p,g) =
      sigma_p * inner(spinMode_p,f).

Using conjugate-linearity in the first entry, this is EXACTLY
the maximal-adjoint test

  inner(conj(sigma_p)*spinMode_p,f) =
      inner(spinMode_p,Df).

Because D is independently proved DENSELY DEFINED, Mathlib's
genuine adjoint-domain criterion and uniqueness imply

  spinMode_p in domain(D†),
  D† spinMode_p = conj(sigma_p)*spinMode_p.

This is a real associated-spin Hilbert ADJOINT spectral endpoint,
not just a formally conjugated scalar multiplier. It uses
the GLOBAL adjoint-domain functional equation, not merely
orthogonality on a finite basis.

The ORIGINAL first-order multiplier also satisfies
  4*normSq(sigma_p) = original physical odd scalar eigenvalue,
as previously derived from literal Euclidean Wirtinger
differentiation. This file does NOT claim equality of the
WHOLE graph/domain of 4*D†D with the old scalar operator:
its operator-composition domain and closure comparison are the
next J09d3b3b2 mathematical cut.

UNCOMPILED Lean SOURCE CANDIDATES.
No Lean/Lake/tests/CI/Actions; original jorgenson/branch only.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual original associated-spin line Hilbert section vector
from the independently constructed physical-cover twisted/odd
Fourier mode, transported by the MEASURED original double-cover
Borel sign-line unitary, not by a Fourier coefficient definition. -/
noncomputable def originalSpinAssociatedOddHilbertMode
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinAssociatedBorelSectionL2 c a b hb :=
  originalSpinGeometricSectionL2Unitary c a b hb
    (originalSpinPhysicalOddFourierBasis c a b hb p)

/-- The genuine ORIGINAL associated-spin section Hilbert mode
is an honest eigenvector of the CLOSED geometric-C²-core
first-order dbar operator with its old independently
differentiated Euclidean original physical symbol. -/
theorem originalSpinAssociatedOddHilbertMode_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    (originalSpinAssociatedOddHilbertMode c a b hb p,
     originalCoverPhysicalDolbeaultSymbol c a b
       (originalSpinPhysicalOddFourierIndex c p) •
       originalSpinAssociatedOddHilbertMode c a b hb p) ∈
      (originalSpinAssociatedClosedDolbeaultOperator c a b hb).graph := by
  let U := originalSpinGeometricSectionL2Unitary c a b hb
  let k := originalSpinPhysicalOddFourierIndex c p
  have hOld := originalSpinPhysicalOddModePair_mem_geometricC2
    c a b hb p
  have hClosed :=
    (originalSpinPhysicalOddGeometricC2Graph_subset_closedFourier
      c a b hb) hOld
  rw [originalSpinAssociatedClosedDolbeaultOperator_graph]
  change
    (U.symm (U (originalSpinPhysicalOddFourierBasis c a b hb p)),
     U.symm
       (originalCoverPhysicalDolbeaultSymbol c a b k •
         U (originalSpinPhysicalOddFourierBasis c a b hb p))) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
  simpa only [map_smul, U.symm_apply_apply] using hClosed

/-- The decisive original odd-COVER Fourier coefficient equation
transported to the TRUE section Hilbert space:
every closed graph pair satisfies an exact scalar coefficient
identity at every original spin mode. It is derived from
the separately constructed ORIGINAL physical complete Fourier
Hilbert basis, not supplied as a desired section eigenvalue. -/
theorem originalSpinAssociatedOddHilbertMode_closedGraph_coefficient
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ)
    (f g : originalSpinAssociatedBorelSectionL2 c a b hb)
    (hfg : (f,g) ∈
      (originalSpinAssociatedClosedDolbeaultOperator c a b hb).graph) :
    inner ℂ (originalSpinAssociatedOddHilbertMode c a b hb p) g =
      originalCoverPhysicalDolbeaultSymbol c a b
        (originalSpinPhysicalOddFourierIndex c p) *
      inner ℂ (originalSpinAssociatedOddHilbertMode c a b hb p) f := by
  let U := originalSpinGeometricSectionL2Unitary c a b hb
  let k := originalSpinPhysicalOddFourierIndex c p
  have hp :
      (U.symm f,U.symm g) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
    rw [originalSpinAssociatedClosedDolbeaultOperator_graph] at hfg
    exact hfg
  have hBasis :
      inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
        (U.symm g) =
        originalCoverPhysicalDolbeaultSymbol c a b k *
          inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
            (U.symm f) := by
    rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph] at hp
    change
      ((U.symm f : originalCoverPhysicalOddL2 c a b hb).val,
       (U.symm g : originalCoverPhysicalOddL2 c a b hb).val) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph at hp
    rw [originalCoverPhysicalDolbeaultFourierOperator_graph] at hp
    exact hp k
  have hG :
      inner ℂ (originalSpinAssociatedOddHilbertMode c a b hb p) g =
        inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
          (U.symm g) := by
    change inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p))
      g = _
    calc
      inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p)) g =
          inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p))
            (U (U.symm g)) := by rw [U.apply_symm_apply]
      _ = inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
            (U.symm g) := U.inner_map_map _ _
  have hF :
      inner ℂ (originalSpinAssociatedOddHilbertMode c a b hb p) f =
        inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
          (U.symm f) := by
    change inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p))
      f = _
    calc
      inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p)) f =
          inner ℂ (U (originalSpinPhysicalOddFourierBasis c a b hb p))
            (U (U.symm f)) := by rw [U.apply_symm_apply]
      _ = inner ℂ (originalSpinPhysicalOddFourierBasis c a b hb p)
            (U.symm f) := U.inner_map_map _ _
  rw [hG,hF]
  exact hBasis

/-- A REAL odd-spin associated-line Fourier mode is in
the GENUINE maximal HILBERT ADJOINT domain. This follows
from the full closed-graph coefficient identity for ALL
domain vectors, not from a finite-core-only formality. -/
theorem originalSpinAssociatedOddHilbertMode_mem_adjoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinAssociatedOddHilbertMode c a b hb p ∈
      (originalSpinAssociatedClosedDolbeaultHilbertAdjoint
        c a b hb).domain := by
  let T := originalSpinAssociatedClosedDolbeaultOperator c a b hb
  let v := originalSpinAssociatedOddHilbertMode c a b hb p
  let sigma := originalCoverPhysicalDolbeaultSymbol c a b
    (originalSpinPhysicalOddFourierIndex c p)
  apply LinearPMap.mem_adjoint_domain_of_exists
  refine ⟨(star sigma) • v,?_⟩
  intro x
  have hx : ((x : originalSpinAssociatedBorelSectionL2 c a b hb),T x) ∈
      T.graph := T.mem_graph x
  have hcoeff := originalSpinAssociatedOddHilbertMode_closedGraph_coefficient
    c a b hb p x (T x) hx
  rw [inner_smul_left,starRingEnd_apply,star_star]
  exact hcoeff.symm

/-- ORIGINAL measured spin-line TRUE HILBERT ADJOINT
on the actual physical twisted spin Fourier mode has
the CONJUGATE first-order Euclidean symbol. This uses
the independently established domain density and
Mathlib's maximal Hilbert adjoint uniqueness principle. -/
theorem originalSpinAssociatedOddHilbertMode_adjoint_eigen
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    (originalSpinAssociatedClosedDolbeaultHilbertAdjoint c a b hb)
      ⟨originalSpinAssociatedOddHilbertMode c a b hb p,
       originalSpinAssociatedOddHilbertMode_mem_adjoint c a b hb p⟩ =
      (star (originalCoverPhysicalDolbeaultSymbol c a b
        (originalSpinPhysicalOddFourierIndex c p))) •
        originalSpinAssociatedOddHilbertMode c a b hb p := by
  let T := originalSpinAssociatedClosedDolbeaultOperator c a b hb
  let v := originalSpinAssociatedOddHilbertMode c a b hb p
  let sigma := originalCoverPhysicalDolbeaultSymbol c a b
    (originalSpinPhysicalOddFourierIndex c p)
  apply LinearPMap.adjoint_apply_eq
    (originalSpinAssociatedClosedDolbeaultOperator_dense_domain
      c a b hb)
  intro x
  have hx : ((x : originalSpinAssociatedBorelSectionL2 c a b hb),T x) ∈
      T.graph := T.mem_graph x
  have hcoeff := originalSpinAssociatedOddHilbertMode_closedGraph_coefficient
    c a b hb p x (T x) hx
  rw [inner_smul_left,starRingEnd_apply,star_star]
  exact hcoeff.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
