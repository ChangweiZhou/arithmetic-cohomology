module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexL2
public import RequestProject.Jorgenson.ForwardFlatTorusComplexHomeomorph
public import RequestProject.Jorgenson.ForwardSpinCoverReducedPeriodSpectrum
public import RequestProject.Jorgenson.ForwardLpMeasureEquiv
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine reduced-cover quotient deck homeomorphism and L² pullback unitary

For each of the ORIGINAL x/y/diagonal index-two covering sublattices,
the preceding producer identifies the primitive-period reduced torus

    tau_x=tau/2, tau_y=2*tau, tau_diag=(1+tau)/2.

This source takes the ALREADY CONSTRUCTED complex-period quotient,
its normalized Euclidean-area probability measure and its genuine L²
unitary to the Fourier torus. The actual nontrivial deck translation
is HALF the relevant original primitive period:

    x,diagonal : (u,v) -> (u+1/2,v);
    y          : (u,v) -> (u,v+1/2).

This is a continuous order-two translation of the geometric quotient.
Haar invariance proves that its composition operator is an ACTUAL
unitary on the quotient L², not a freely specified Hilbert isometry.

The physical original cover periods are (2,tau), (1,2tau) and
(2,1+tau). Their deck displacement is respectively 1,tau,1;
the reduced complex coordinate displacement is 1/2,tau,tau'_diag?
The x/diagonal reduced displacement is 1/2, while y is tau.
Original cover and reduced quotient are related by the literal
positive homothety L=2,1,2; the physical homothety measure and
differential graph transport are separately tracked at J09d.

No declaration in this module asserts that a Fourier coefficient
model IS the closed spin Dolbeault operator. That comparison and its
canonical Quillen frame remain open.

The quotient map and unitary below are constructed from the actual period geometry.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance spinCoverDeckCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- True nonidentity two-torsion translation on the REDUCED cover
period coordinates; the y cover uses its second primitive period. -/
def originalCoverDeckHalfTurn (c : SpinDoubleCoverKind) :
    UnitAddTorus (Fin 2) :=
  match c with
  | .x => ![((1/2 : ℝ) : UnitAddCircle), 0]
  | .y => ![0, ((1/2 : ℝ) : UnitAddCircle)]
  | .diagonal => ![((1/2 : ℝ) : UnitAddCircle), 0]

private theorem originalCoverHalfCircle_add_self :
    (((1/2 : ℝ) : UnitAddCircle) +
      ((1/2 : ℝ) : UnitAddCircle)) = 0 := by
  calc
    (((1/2 : ℝ) : UnitAddCircle) + ((1/2 : ℝ) : UnitAddCircle)) =
        (((1/2 + 1/2 : ℝ)) : UnitAddCircle) := rfl
    _ = ((1 : ℝ) : UnitAddCircle) :=
      congrArg (fun x : ℝ => (x : UnitAddCircle)) (by norm_num)
    _ = 0 := AddCircle.coe_period (1 : ℝ)

/-- Every original index-two cover deck move has order two; the
integer parity involution is therefore a TRUE geometric deck action. -/
theorem originalCoverDeckHalfTurn_add_self
    (c : SpinDoubleCoverKind) :
    originalCoverDeckHalfTurn c + originalCoverDeckHalfTurn c = 0 := by
  funext i
  cases c <;> fin_cases i
  all_goals first
    | exact originalCoverHalfCircle_add_self
    | exact add_zero (0 : UnitAddCircle)

/-- A homeomorphism of the actual reduced geometric cover,
defined by addition of its genuine half-primitive-period deck move
in the proved complex-quotient coordinates. -/
def originalCoverDeckQuotientHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (hb : 0 < b) :
    (ℂ ⧸ flatComplexPeriodLattice
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne') ≃ₜ
    (ℂ ⧸ flatComplexPeriodLattice
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne') :=
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  (flatComplexQuotientHomeomorph A B hB).trans
    ((Homeomorph.addLeft (originalCoverDeckHalfTurn c)).trans
      (flatComplexQuotientHomeomorph A B hB).symm)

/-- The actual quotient deck homeomorphism squares to the identity,
not merely its Fourier matrix. -/
theorem originalCoverDeckQuotient_involutive
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (hb : 0 < b)
    (z : ℂ ⧸ flatComplexPeriodLattice
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne') :
    originalCoverDeckQuotientHomeomorph c a b hb
      (originalCoverDeckQuotientHomeomorph c a b hb z) = z := by
  let E := flatComplexQuotientHomeomorph
    (ForwardElliptic.originalCoverReducedA c a)
    (ForwardElliptic.originalCoverReducedB c b)
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  apply E.injective
  change E (E.symm (originalCoverDeckHalfTurn c +
      E (E.symm (originalCoverDeckHalfTurn c + E z)))) = E z
  rw [E.apply_symm_apply, E.apply_symm_apply,
    ← add_assoc, originalCoverDeckHalfTurn_add_self, zero_add]

/-- The genuinely existing Haar probability volume is invariant
under the ACTUAL half-primitive deck translation on the
two-dimensional coordinate torus. -/
theorem originalCoverDeckTorus_measurePreserving
    (c : SpinDoubleCoverKind) :
    MeasurePreserving
      (MeasurableEquiv.addLeft (originalCoverDeckHalfTurn c))
      (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  change MeasurePreserving (fun x i => originalCoverDeckHalfTurn c i + x i)
    (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle))
    (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle))
  exact measurePreserving_pi _ _ (fun i =>
    measurePreserving_add_left AddCircle.haarAddCircle (originalCoverDeckHalfTurn c i))

/-- The deck translation induces a true L² unitary on the
Fourier torus via its proved measure-preserving equivalence. -/
def originalCoverDeckTorusL2Equiv
    (c : SpinDoubleCoverKind) :
    FlatTorusL2 ≃ₗᵢ[ℂ] FlatTorusL2 :=
  measureEquivL2
    (MeasurableEquiv.addLeft (originalCoverDeckHalfTurn c))
    (originalCoverDeckTorus_measurePreserving c)

/-- The deck action on actual L² representatives is literal
composition by its geometric half-period, almost everywhere. -/
theorem originalCoverDeckTorusL2_coeFn
    (c : SpinDoubleCoverKind) (f : FlatTorusL2) :
    originalCoverDeckTorusL2Equiv c f =ᵐ[volume]
      (fun z => f (originalCoverDeckHalfTurn c + z)) :=
  measureEquivL2_coeFn _ _ f

/-- Actual reduced complex-cover L² unitary: conjugate the
real geometric half-period translation by the previously proved
period quotient L² equivalence. NO Hilbert-space isometry
is inserted as a premise. -/
def originalCoverDeckGeometricL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' ≃ₗᵢ[ℂ]
    FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' :=
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  ((flatComplexQuotientL2Equiv A B hB).symm.trans
    (originalCoverDeckTorusL2Equiv c)).trans
      (flatComplexQuotientL2Equiv A B hB)

/-- The genuinely constructed quotient-deck unitary preserves the
area-normalized Hilbert norm, independent of Fourier summations. -/
theorem originalCoverDeckGeometricL2_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : FlatComplexQuotientL2
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne') :
    ‖originalCoverDeckGeometricL2Equiv c a b hb f‖ = ‖f‖ :=
  (originalCoverDeckGeometricL2Equiv c a b hb).norm_map f

end ArithCoh.Jorgenson.ForwardFlatTorus
