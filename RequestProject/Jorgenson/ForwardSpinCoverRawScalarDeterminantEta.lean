module

public import RequestProject.Jorgenson.ForwardSpinCoverReducedPoleClear
public import RequestProject.Jorgenson.ForwardEllipticRawScalarDeterminantEta
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Actual index-two COVER zeta determinant: correct metric and eta factors

The independently defined original covering scalar spectral
zeta is now proved equal, on a genuine complex neighborhood of s=0,
to L²^s times the genuine original reduced-modulus scalar spectral
zeta. This source DIFFERENTIATES that equality at the true zero
mode, accounting for Z_reduced(0)=-1:

  Z_cover'(0)=Z_raw,reduced'(0)-log(L²);
  det' Delta_cover = L² * det' Delta_raw,reduced.

Using the independently constructed J08 raw scalar determinant
  det' Delta_raw(1,tau')=(Im tau')²*|eta(tau')|^4,
we obtain, for the THREE original 2-sheeted scalar covering tori,

  det'_x = b²*|eta(tau/2)|^4,
  det'_y = 4*b²*|eta(2*tau)|^4,
  det'_diagonal = b²*|eta((1+tau)/2)|^4.

The factors 1,4,1 are NOT guessed spin normalizations; they follow
from actual primitive periods and Z(0)=-1. In particular L²=4
is essential for the x and diagonal covers, whereas L²=1 for y.

No Lean/Lake compilation/CI, and no invented eta-valued cover
determinant. This is a source-level candidate.
-/

@[expose] public noncomputable section

open Complex Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Differentiate the actual cover primitive-length power at zero,
without assuming the derivative is a desired constant. -/
theorem originalCoverLengthPower_hasDerivAt_zero
    (c : SpinDoubleCoverKind) :
    HasDerivAt
      (fun s : ℂ => ((originalCoverLengthSquare c : ℝ) : ℂ)^s)
      (Complex.log ((originalCoverLengthSquare c : ℝ) : ℂ)) 0 := by
  have hpos : 0 < originalCoverLengthSquare c :=
    originalCoverLengthSquare_pos c
  have hne : ((originalCoverLengthSquare c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have h := (hasDerivAt_id (0:ℂ)).const_cpow
    (c := ((originalCoverLengthSquare c : ℝ) : ℂ))
    (Or.inl hne)
  convert h using 1 <;> simp

/-- Actual original two-sheeted cover zeta derivative at zero:
the scalar zero mode contributes the crucial NEGATIVE log scale. -/
theorem originalCoverZeta_deriv_zero_from_reducedRaw
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    deriv (originalEllipticCoverZeta c a b hb) 0 =
      deriv (originalEllipticScalarZeta
        (originalCoverReducedA c a) (originalCoverReducedB c b)
        (originalCoverReducedB_pos c b hb)) 0 -
          Complex.log ((originalCoverLengthSquare c : ℝ) : ℂ) := by
  have hevent := originalCoverZeta_eventuallyEq_scaledReducedAtZero
    c a b hb
  have hRaw := (originalEllipticScalarZeta_differentiableAt_zero
    (originalCoverReducedA c a) (originalCoverReducedB c b)
    (originalCoverReducedB_pos c b hb)).hasDerivAt
  have hScale := originalCoverLengthPower_hasDerivAt_zero c
  have hd := (hScale.mul hRaw).deriv
  simp only [Pi.mul_def] at hd
  have hEq := Filter.EventuallyEq.deriv_eq hevent
  rw [hEq,hd,
    originalEllipticScalarZeta_zero
      (originalCoverReducedA c a) (originalCoverReducedB c b)
      (originalCoverReducedB_pos c b hb)]
  simp only [cpow_zero,one_mul,mul_neg,neg_mul,mul_one]
  ring

/-- The cover scalar determinant is the TRUE reduced raw scalar
determinant times the actual Euclidean primitive-length square.
No special value is inserted into the definition of either side. -/
theorem originalCoverDeterminant_eq_scaledReducedRaw
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant c a b hb =
      ((originalCoverLengthSquare c : ℝ) : ℂ) *
        originalEllipticScalarDeterminant
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) := by
  rw [originalEllipticCoverDeterminant,
    originalCoverZeta_deriv_zero_from_reducedRaw c a b hb,
    originalEllipticScalarDeterminant]
  have hpos : 0 < originalCoverLengthSquare c :=
    originalCoverLengthSquare_pos c
  have hnonzero : ((originalCoverLengthSquare c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  calc
    Complex.exp
      (-(deriv (originalEllipticScalarZeta
        (originalCoverReducedA c a) (originalCoverReducedB c b)
        (originalCoverReducedB_pos c b hb)) 0 -
          Complex.log ((originalCoverLengthSquare c : ℝ) : ℂ))) =
      Complex.exp (Complex.log ((originalCoverLengthSquare c : ℝ) : ℂ) -
        deriv (originalEllipticScalarZeta
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb)) 0) := by
            congr 1
            ring
    _ = Complex.exp (Complex.log ((originalCoverLengthSquare c : ℝ) : ℂ)) *
          Complex.exp (-(deriv (originalEllipticScalarZeta
            (originalCoverReducedA c a) (originalCoverReducedB c b)
            (originalCoverReducedB_pos c b hb)) 0)) := by
            rw [sub_eq_add_neg,Complex.exp_add]
    _ = _ := by rw [Complex.exp_log hnonzero]

/-- General formula BEFORE specializing x/y/diagonal, showing
explicitly the cover length L² and reduced fundamental-cell area. -/
theorem originalCoverDeterminant_eq_eta_general
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant c a b hb =
      (((originalCoverLengthSquare c *
        (originalCoverReducedB c b)^2 *
        ‖ModularForm.eta
          (originalEllipticTau
            (originalCoverReducedA c a)
            (originalCoverReducedB c b))‖^4 : ℝ) : ℂ)) := by
  rw [originalCoverDeterminant_eq_scaledReducedRaw c a b hb,
    originalEllipticScalarDeterminant_eq_eta
      (originalCoverReducedA c a) (originalCoverReducedB c b)
      (originalCoverReducedB_pos c b hb)]
  push_cast
  ring

/-- x sheet: lattice (2,tau), modulus tau/2, primitive length L=2.
The physical determinant has NO spurious factor 1/4. -/
theorem originalXCoverDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant SpinDoubleCoverKind.x a b hb =
      (((b^2 * ‖ModularForm.eta
        (originalEllipticTau (a/2) (b/2))‖^4 : ℝ) : ℂ)) := by
  rw [originalCoverDeterminant_eq_eta_general]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  push_cast
  ring

/-- y sheet: lattice (1,2*tau), modulus 2*tau, primitive length L=1.
The physical determinant carries the factor 4 from Im(2*tau)^2. -/
theorem originalYCoverDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant SpinDoubleCoverKind.y a b hb =
      (((4*b^2 * ‖ModularForm.eta
        (originalEllipticTau (2*a) (2*b))‖^4 : ℝ) : ℂ)) := by
  rw [originalCoverDeterminant_eq_eta_general]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  push_cast
  ring

/-- diagonal sheet: lattice (2,1+tau), modulus (1+tau)/2,
primitive length L=2, and again NO spurious 1/4. -/
theorem originalDiagonalCoverDeterminant_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant
      SpinDoubleCoverKind.diagonal a b hb =
      (((b^2 * ‖ModularForm.eta
        (originalEllipticTau ((a+1)/2) (b/2))‖^4 : ℝ) : ℂ)) := by
  rw [originalCoverDeterminant_eq_eta_general]
  simp only [originalCoverLengthSquare,originalCoverReducedA,
    originalCoverReducedB]
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardElliptic
