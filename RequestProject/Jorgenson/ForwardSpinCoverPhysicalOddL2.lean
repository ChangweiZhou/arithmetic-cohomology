module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalFourierBasis
public import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricFourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

/-!
# The ACTUAL physical covering deck L² involution and closed odd Hilbert sector

The old Fourier sign was only a coefficient-space involution.
The current branch now constructs (i) the literal PHYSICAL covering
complex quotient by original periods, (ii) normalized Euclidean
quotient L², and (iii) an ACTUAL geometric deck L² unitary from
translation by the nontrivial original spatial period.

This source proves that the actual L² deck action has order two,
diagonalizes in the proved physical-cover Fourier Hilbert basis
with EXACTLY the old x/y/diagonal integer parity signs, and
constructs its genuine CLOSED anti-invariant L² subspace.

The explicit odd/even orthogonal projections
  odd(f) = (f-Df)/2, even(f)=(f+Df)/2
are derived from that actual geometric deck involution.
This is a physical quotient Hilbert-space decomposition, not a
freely chosen spectral record.

A later module must still prove the physical closed covering
Laplacian preserves these subspaces and package the restricted
closed operator, then identify it with actual twisted spin
Dolbeault/Dirac sections and canonical Quillen metric.

The original geometric carriers and public declarations are retained.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance physicalOddCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The actual Haar-measure-preserving deck composition on the
coordinate torus has order two AS AN L² UNITARY, not only pointwise
on the underlying homeomorphism. -/
theorem originalCoverDeckTorusL2_involutive
    (c : SpinDoubleCoverKind) (f : FlatTorusL2) :
    originalCoverDeckTorusL2Equiv c
      (originalCoverDeckTorusL2Equiv c f) = f := by
  apply Lp.ext
  have h0 := originalCoverDeckTorusL2_coeFn c
    (originalCoverDeckTorusL2Equiv c f)
  have h1 := (originalCoverDeckTorus_measurePreserving c).quasiMeasurePreserving.ae
      (originalCoverDeckTorusL2_coeFn c f)
  filter_upwards [h0,h1] with z hz hz1
  calc
    _ = (originalCoverDeckTorusL2Equiv c f)
      (originalCoverDeckHalfTurn c + z) := hz
    _ = f (originalCoverDeckHalfTurn c +
        (originalCoverDeckHalfTurn c + z)) := hz1
    _ = f z := by
        rw [← add_assoc,originalCoverDeckHalfTurn_add_self,zero_add]

/-- The actual physical-complex quotient deck UNITARY is likewise
an involution, transported through the proved original period-cell
L² equivalence (not imposed on Fourier coefficients). -/
theorem originalCoverPhysicalDeckL2_involutive
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalCoverPhysicalDeckL2Equiv c a b hb
      (originalCoverPhysicalDeckL2Equiv c a b hb f) = f := by
  let U := originalCoverPhysicalL2Equiv c a b hb
  let D := originalCoverDeckTorusL2Equiv c
  change U (D (U.symm (U (D (U.symm f))))) = f
  rw [U.symm_apply_apply,originalCoverDeckTorusL2_involutive,
    U.apply_symm_apply]

/-- The true physical covering deck action is diagonal on the
genuine physical quotient Fourier L² basis with the old exact
x/y/diagonal parity/shear character. -/
theorem originalCoverPhysicalDeckL2_fourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalCoverPhysicalDeckL2Equiv c a b hb
      (originalCoverPhysicalFourierBasis c a b hb k) =
      spinCoverDeckSign c (k 0,k 1) •
        originalCoverPhysicalFourierBasis c a b hb k := by
  rw [originalCoverPhysicalFourierBasis_apply]
  let U := originalCoverPhysicalL2Equiv c a b hb
  change U ((originalCoverDeckTorusL2Equiv c)
    (U.symm (U (UnitAddTorus.mFourierLp 2 k)))) = _
  rw [U.symm_apply_apply,originalCoverDeckTorusL2_mFourier,
    map_smul,← originalCoverPhysicalFourierBasis_apply]

/-- A genuinely geometric subspace: the anti-invariant original
physical-cover L² functions, defined from the proved true unitary
deck translation, not from Fourier coefficient parity by fiat. -/
def originalCoverPhysicalOddL2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ (OriginalCoverPhysicalL2 c a b hb) where
  carrier := {f | originalCoverPhysicalDeckL2Equiv c a b hb f = -f}
  zero_mem' := by
    change originalCoverPhysicalDeckL2Equiv c a b hb 0 = -0
    simp
  add_mem' := by
    intro f g hf hg
    change originalCoverPhysicalDeckL2Equiv c a b hb (f+g)=-(f+g)
    rw [map_add,hf,hg]
    module
  smul_mem' := by
    intro x f hf
    change originalCoverPhysicalDeckL2Equiv c a b hb (x • f)= -(x • f)
    rw [map_smul,hf]
    module

def originalCoverPhysicalEvenL2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ (OriginalCoverPhysicalL2 c a b hb) where
  carrier := {f | originalCoverPhysicalDeckL2Equiv c a b hb f = f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change originalCoverPhysicalDeckL2Equiv c a b hb (f+g)=f+g
    rw [map_add,hf,hg]
  smul_mem' := by
    intro x f hf
    change originalCoverPhysicalDeckL2Equiv c a b hb (x•f)=x•f
    rw [map_smul,hf]

/-- The anti-invariant subspace of the ACTUAL physical quotient
Hilbert space is closed, because the geometric deck L² unitary is
continuous and negation is continuous. -/
theorem originalCoverPhysicalOddL2_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) := by
  change IsClosed
    {f : OriginalCoverPhysicalL2 c a b hb |
      originalCoverPhysicalDeckL2Equiv c a b hb f = -f}
  exact isClosed_eq
    (originalCoverPhysicalDeckL2Equiv c a b hb).continuous
    continuous_neg

theorem originalCoverPhysicalEvenL2_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalCoverPhysicalEvenL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) := by
  change IsClosed
    {f : OriginalCoverPhysicalL2 c a b hb |
      originalCoverPhysicalDeckL2Equiv c a b hb f = f}
  exact isClosed_eq
    (originalCoverPhysicalDeckL2Equiv c a b hb).continuous continuous_id

def originalCoverPhysicalOddPart
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    OriginalCoverPhysicalL2 c a b hb :=
  (1/2 : ℂ) •
    (f-originalCoverPhysicalDeckL2Equiv c a b hb f)

def originalCoverPhysicalEvenPart
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    OriginalCoverPhysicalL2 c a b hb :=
  (1/2 : ℂ) •
    (f+originalCoverPhysicalDeckL2Equiv c a b hb f)

/-- TRUE odd projection: its image lies in the original physical
deck-anti-invariant Hilbert subspace. -/
theorem originalCoverPhysicalOddPart_mem
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalCoverPhysicalOddPart c a b hb f ∈
      originalCoverPhysicalOddL2 c a b hb := by
  change originalCoverPhysicalDeckL2Equiv c a b hb
      (originalCoverPhysicalOddPart c a b hb f) =
      -originalCoverPhysicalOddPart c a b hb f
  unfold originalCoverPhysicalOddPart
  rw [map_smul,map_sub,originalCoverPhysicalDeckL2_involutive]
  module

theorem originalCoverPhysicalEvenPart_mem
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalCoverPhysicalEvenPart c a b hb f ∈
      originalCoverPhysicalEvenL2 c a b hb := by
  change originalCoverPhysicalDeckL2Equiv c a b hb
      (originalCoverPhysicalEvenPart c a b hb f) =
      originalCoverPhysicalEvenPart c a b hb f
  unfold originalCoverPhysicalEvenPart
  rw [map_smul,map_add,originalCoverPhysicalDeckL2_involutive]
  module

/-- Every original physical covering L² function is EXACTLY
the sum of its geometrically defined even and odd deck parts. -/
theorem originalCoverPhysical_even_add_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalCoverPhysicalEvenPart c a b hb f +
      originalCoverPhysicalOddPart c a b hb f = f := by
  unfold originalCoverPhysicalEvenPart originalCoverPhysicalOddPart
  module

end ArithCoh.Jorgenson.ForwardFlatTorus
