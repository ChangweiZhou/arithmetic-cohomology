module

public import RequestProject.Jorgenson.ForwardSpinCoverRawScalarDeterminantEta
public import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# All THREE genuine elliptic twisted Fourier zeta determinants

The original x/y/diagonal cover heat traces split through proved
global integer parity/shear equivalences:
    Z_cover,c = Z_base + Z_twisted,c,   near s=0.
The scalar cover determinants are computed independently from their
correct primitive-period raw operators in the preceding module.
The base scalar determinant comes from the independently proved J08
original heat-defined zeta, not an eta-valued definition.

Therefore the original nontrivial half-characteristic Laplacians have

 D_(1/2,0)(tau)   = |eta(tau/2)/eta(tau)|^4,
 D_(0,1/2)(tau)   = 4*|eta(2*tau)/eta(tau)|^4,
 D_(1/2,1/2)(tau) = |eta((1+tau)/2)/eta(tau)|^4.

The factor FOUR in the middle identity is geometric; the other
two factors one come from 4*(b/2)^2=b^2. This is not the
unproved canonical Dolbeault/Quillen metric identity: these are
zeta determinants of the ORIGINAL shifted Fourier Laplacians.
The original closed twisted operator and canonical spin line
comparison are the next remaining mathematical producers.

No Lean/Lake compilation or CI. Source-level candidate only.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Exact original cover-to-base eta determinant quotient for EACH
of the three old spin structures, before simplifying physical
primitive-period coefficients. -/
theorem originalSpinZetaDeterminant_eq_coverEtaRatio
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinZetaDeterminant a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c) =
      (((originalCoverLengthSquare c *
        (originalCoverReducedB c b)^2 *
        ‖ModularForm.eta
          (originalEllipticTau
            (originalCoverReducedA c a)
            (originalCoverReducedB c b))‖^4) /
       (b^2 * ‖ModularForm.eta (originalEllipticTau a b)‖^4)
       : ℝ) := by
  rw [originalSpinZetaDeterminant_eq_cover_div_scalar,
    originalCoverDeterminant_eq_eta_general c a b hb,
    originalEllipticScalarDeterminant_eq_eta a b hb]
  push_cast
  rfl

/-- Actual original x-twisted Fourier determinant, not a
separately postulated second Kronecker special value. -/
theorem originalXSpinFourierDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.x)
      (spinCoverDelta SpinDoubleCoverKind.x)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.x) =
      (((‖ModularForm.eta
        (originalEllipticTau (a/2) (b/2))‖^4 /
        ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ) := by
  rw [originalSpinZetaDeterminant_eq_coverEtaRatio]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  have hb0 : b^2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hη : ‖ModularForm.eta (originalEllipticTau a b)‖ ≠ 0 :=
    (originalEllipticEta_norm_pos a b hb).ne'
  have hη4 : ‖ModularForm.eta (originalEllipticTau a b)‖^4 ≠ 0 :=
    pow_ne_zero 4 hη
  congr 1
  field_simp [hb0,hη4]
  ring

/-- The original y-twist requires the genuine FOUR from Im(2*tau)^2,
which must not be dropped by a unit-area simplification. -/
theorem originalYSpinFourierDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.y)
      (spinCoverDelta SpinDoubleCoverKind.y)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.y) =
      (((4 * ‖ModularForm.eta
        (originalEllipticTau (2*a) (2*b))‖^4 /
        ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ) := by
  rw [originalSpinZetaDeterminant_eq_coverEtaRatio]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  have hb0 : b^2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hη : ‖ModularForm.eta (originalEllipticTau a b)‖ ≠ 0 :=
    (originalEllipticEta_norm_pos a b hb).ne'
  have hη4 : ‖ModularForm.eta (originalEllipticTau a b)‖^4 ≠ 0 :=
    pow_ne_zero 4 hη
  congr 1
  field_simp [hb0,hη4]
  ring

/-- The diagonal twisted determinant is the genuine geometrically
sheared cover, with both half-shifts and exactly one harmonic
zero mode in its scalar covering numerator. -/
theorem originalDiagonalSpinFourierDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.diagonal)
      (spinCoverDelta SpinDoubleCoverKind.diagonal)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.diagonal) =
      (((‖ModularForm.eta
        (originalEllipticTau ((a+1)/2) (b/2))‖^4 /
        ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ) := by
  rw [originalSpinZetaDeterminant_eq_coverEtaRatio]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  have hb0 : b^2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hη : ‖ModularForm.eta (originalEllipticTau a b)‖ ≠ 0 :=
    (originalEllipticEta_norm_pos a b hb).ne'
  have hη4 : ‖ModularForm.eta (originalEllipticTau a b)‖^4 ≠ 0 :=
    pow_ne_zero 4 hη
  congr 1
  field_simp [hb0,hη4]
  ring

/-- A single reusable source-level endpoint collecting the
three genuinely different parity/character sectors. -/
theorem originalThreeSpinFourierDeterminants_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    (originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.x)
      (spinCoverDelta SpinDoubleCoverKind.x)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.x) =
       (((‖ModularForm.eta
           (originalEllipticTau (a/2) (b/2))‖^4 /
         ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ)) ∧
    (originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.y)
      (spinCoverDelta SpinDoubleCoverKind.y)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.y) =
       (((4 * ‖ModularForm.eta
           (originalEllipticTau (2*a) (2*b))‖^4 /
         ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ)) ∧
    (originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon SpinDoubleCoverKind.diagonal)
      (spinCoverDelta SpinDoubleCoverKind.diagonal)
      (spinCoverCharacter_nontrivial SpinDoubleCoverKind.diagonal) =
       (((‖ModularForm.eta
           (originalEllipticTau ((a+1)/2) (b/2))‖^4 /
         ‖ModularForm.eta (originalEllipticTau a b)‖^4 : ℝ) : ℂ)) := by
  exact ⟨originalXSpinFourierDeterminant_eq_eta a b hb,
    originalYSpinFourierDeterminant_eq_eta a b hb,
    originalDiagonalSpinFourierDeterminant_eq_eta a b hb⟩

end ArithCoh.Jorgenson.ForwardElliptic
