module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddClosed
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalQuotient
public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHolonomy
public import RequestProject.Jorgenson.ForwardSpinCoverParityIndex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# ORIGINAL PHYSICAL COVER to BASE: explicit double-cover map and spin waves

The source frontier is now the genuinely original spin line, not
the covering scalar eta determinant.

This file independently constructs the two-sheeted cover-to-base
coordinate map from the ACTUAL primitive periods:

  x       (u,v) -> (2u, v)
  y       (u,v) -> (u, 2v)
  diagonal(u,v) -> (2u+v, v).

Here (u,v) are ORIGINAL physical cover primitive-period coordinates,
and the output is in the original base period coordinates. These are
not arbitrary Fourier reindexing maps: they are exactly the physical
plane identities

  2u+tau*v,
  u+2tau*v,
  2u+(1+tau)*v = (2u+v)+tau*v.

On the quotient, the deck half-turn lies in the kernel of this
map; thus the two physical cover sheets map to the same BASE point.

The ORIGINAL complex scalar plane waves and the ACTUAL half-spin
character-equivariant plane waves pull back to integral cover
Fourier frequencies via the already checked parity/shear bijection:

  pullback(phi_base(m,n)) = phi_cover(E_c(inl(m,n))),
  pullback(phi_spin(m,n)) = phi_cover(E_c(inr(m,n))).

This is a pointwise equality of genuine differentiated
wavefunctions, not a prescribed spin spectral determinant.
It is the geometric core of the future anti-invariant covering
L² / flat spin bundle identification.

No Lean/Lake compilation, CI or new branch; source candidates only.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual real-coordinate first BASE period coordinate of
a point in the original physical index-two covering cell. -/
def originalCoverBaseRealX
    (c : SpinDoubleCoverKind) (u v : ℝ) : ℝ :=
  match c with
  | .x => 2*u
  | .y => u
  | .diagonal => 2*u+v

/-- Actual real-coordinate second BASE period coordinate. -/
def originalCoverBaseRealY
    (c : SpinDoubleCoverKind) (u v : ℝ) : ℝ :=
  match c with
  | .x => v
  | .y => 2*v
  | .diagonal => v

/-- The true physical covering-plane period coordinate factors
through the ORIGINAL base period coordinate map, with no
assumptions about a covering map. -/
theorem originalCoverPhysicalBasePlane_factor
    (c : SpinDoubleCoverKind) (a b u v : ℝ) :
    (originalCoverPhysicalLength c : ℂ) *
      flatPeriodCoordinate
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b) (u,v) =
      flatPeriodCoordinate a b
        (originalCoverBaseRealX c u v,
         originalCoverBaseRealY c u v) := by
  cases c <;>
    simp [originalCoverPhysicalLength,
      ForwardElliptic.originalCoverReducedA,
      ForwardElliptic.originalCoverReducedB,
      originalCoverBaseRealX,originalCoverBaseRealY,
      flatPeriodCoordinate] <;> push_cast <;> ring

/-- The actual group homomorphism of geometric cover period
coordinates onto base torus period coordinates. -/
def originalCoverToBaseTorusHom
    (c : SpinDoubleCoverKind) :
    (UnitAddTorus (Fin 2)) →+ (UnitAddTorus (Fin 2)) where
  toFun z :=
    match c with
    | .x => ![2 • z 0,z 1]
    | .y => ![z 0,2 • z 1]
    | .diagonal => ![2 • z 0+z 1,z 1]
  map_zero' := by
    ext i
    cases c <;> fin_cases i <;> simp
  map_add' := by
    intro z w
    ext i
    cases c <;> fin_cases i <;>
      simp [smul_add,add_smul,add_comm,add_left_comm,add_assoc]

/-- This is a genuine TWO-SHEET quotient map, because the
nonidentity physical-cover deck translation lies in its kernel. -/
theorem originalCoverToBaseTorusHom_deck_in_kernel
    (c : SpinDoubleCoverKind) :
    originalCoverToBaseTorusHom c (originalCoverDeckHalfTurn c) = 0 := by
  have ht : (((1/2 : ℝ) : UnitAddCircle) + ((1/2 : ℝ) : UnitAddCircle)) = 0 :=
    congrFun (originalCoverDeckHalfTurn_add_self .x) 0
  simp only [one_div] at ht
  ext i
  cases c <;> fin_cases i <;>
    simp [originalCoverToBaseTorusHom,
      originalCoverDeckHalfTurn,two_smul,ht]

/-- A literal original BASE scalar Fourier plane wave pulled back
through the actual two-sheeted cover-to-base period map. -/
def originalCoverPulledBackScalarWave
    (c : SpinDoubleCoverKind) (m n : ℤ) (u v : ℝ) : ℂ :=
  flatPlaneWave (m : ℝ) (n : ℝ)
    (originalCoverBaseRealX c u v)
    (originalCoverBaseRealY c u v)

/-- A literal ORIGINAL half-characteristic spin Fourier wave
pulled back by the actual original physical covering map. This
is not an arbitrary odd-cover Fourier coefficient function. -/
def originalCoverPulledBackSpinWave
    (c : SpinDoubleCoverKind) (m n : ℤ) (u v : ℝ) : ℂ :=
  spinHalfPlaneWave (spinCoverEpsilon c) (spinCoverDelta c)
    m n (originalCoverBaseRealX c u v)
      (originalCoverBaseRealY c u v)

/-- Original scalar base wave pulls back EXACTLY to the even
integer Fourier modes of the true covering period coordinates. -/
theorem originalCoverPulledBackScalarWave_eq_evenCoverWave
    (c : SpinDoubleCoverKind) (m n : ℤ) (u v : ℝ) :
    originalCoverPulledBackScalarWave c m n u v =
      flatPlaneWave
        (((spinDoubleCoverParityEquiv c (.inl (m,n))).1 : ℤ) : ℝ)
        (((spinDoubleCoverParityEquiv c (.inl (m,n))).2 : ℤ) : ℝ)
        u v := by
  cases c <;>
    simp only [originalCoverPulledBackScalarWave,
      originalCoverBaseRealX,originalCoverBaseRealY,
      spinDoubleCoverParityEquiv,
      xSpinCoverParityEquiv,ySpinCoverParityEquiv,
      diagonalSpinCoverParityEquiv,Equiv.coe_fn_mk,
      flatPlaneWave]
  all_goals push_cast <;> congr 1 <;> ring

/-- Original genuine twisted half-spin wave pulls back EXACTLY
to the odd signed integer Fourier modes of the physical cover,
including the diagonal SHEAR and both half shifts. -/
theorem originalCoverPulledBackSpinWave_eq_oddCoverWave
    (c : SpinDoubleCoverKind) (m n : ℤ) (u v : ℝ) :
    originalCoverPulledBackSpinWave c m n u v =
      flatPlaneWave
        (((spinDoubleCoverParityEquiv c (.inr (m,n))).1 : ℤ) : ℝ)
        (((spinDoubleCoverParityEquiv c (.inr (m,n))).2 : ℤ) : ℝ)
        u v := by
  cases c <;>
    simp only [originalCoverPulledBackSpinWave,
      originalCoverBaseRealX,originalCoverBaseRealY,
      spinHalfPlaneWave,spinHalfFrequencyX,spinHalfFrequencyY,
      halfTwist,spinCoverEpsilon,spinCoverDelta,
      spinDoubleCoverParityEquiv,
      xSpinCoverParityEquiv,ySpinCoverParityEquiv,
      diagonalSpinCoverParityEquiv,Equiv.coe_fn_mk,
      flatPlaneWave]
  all_goals push_cast <;> congr 1 <;> ring

/-- The deck half translation is pointwise trivial on the
original scalar BASE coordinate map (modulo the integer base
period), not merely on Fourier coefficients. -/
theorem originalCoverToBaseTorusHom_deck_eq
    (c : SpinDoubleCoverKind)
    (z : UnitAddTorus (Fin 2)) :
    originalCoverToBaseTorusHom c
      (originalCoverDeckHalfTurn c+z) =
        originalCoverToBaseTorusHom c z := by
  rw [map_add, originalCoverToBaseTorusHom_deck_in_kernel,zero_add]

end ArithCoh.Jorgenson.ForwardFlatTorus
