module

public import RequestProject.Jorgenson.ForwardEllipticThirdKindAutomorphy
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-!
# The elliptic two-point third-kind connection

The difference of the two genuine Jacobi theta logarithmic derivatives is
exactly doubly periodic away from the translated theta zeros. This is a
concrete global meromorphic coefficient on the elliptic normalization.
Proving simple zeros / residues and integral A/B normalization inside
Lean remains separate from these source-level automorphy proofs.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardElliptic

open Complex

/-- Local logarithmic derivative of theta, defined off its zero divisor. -/
def markedLogSlope (τ P z : ℂ) : ℂ :=
  markedThetaPrime τ P z / markedTheta τ P z

/-- Derivative of the actual (summably-defined) marked theta function. -/
theorem markedTheta_hasDerivAt (τ P z : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (markedTheta τ P) (markedThetaPrime τ P z) z := by
  have hlin : HasDerivAt (fun x : ℂ => x - P - halfPeriod τ) 1 z := by
    simpa only [one_mul] using
      ((hasDerivAt_id (x := z)).sub_const P).sub_const (halfPeriod τ)
  have htheta :=
    (hasDerivAt_jacobiTheta₂_fst (z - P - halfPeriod τ) hτ).comp z hlin
  simpa only [one_mul, markedTheta, markedThetaPrime, Function.comp_def]
    using htheta

/-- The logarithmic slope is invariant under the A-cycle translation. -/
theorem markedLogSlope_add_one (τ P z : ℂ) :
    markedLogSlope τ P (z + 1) = markedLogSlope τ P z := by
  unfold markedLogSlope
  rw [markedThetaPrime_add_one, markedTheta_add_one]

/-- Each marked logarithmic slope has the same -2*pi*i B-translation defect. -/
theorem markedLogSlope_add_tau (τ P z : ℂ)
    (h : markedTheta τ P z ≠ 0) :
    markedLogSlope τ P (z + τ) =
      markedLogSlope τ P z - 2 * (Real.pi : ℂ) * Complex.I := by
  unfold markedLogSlope
  rw [markedThetaPrime_add_tau, markedTheta_add_tau]
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I *
      (τ + 2 * (z - P - halfPeriod τ))) ≠ 0 := Complex.exp_ne_zero _
  field_simp [h, hexp]
  ring

/-- Coefficient of the meromorphic third-kind differential with two
marked points. Its residues are +1 and -1 mathematically, once the
simple-zero lemma for the shifted theta is supplied. -/
def thirdKindCoefficient (τ P Q z : ℂ) : ℂ :=
  markedLogSlope τ P z - markedLogSlope τ Q z

/-- Exact periodicity for the first elliptic lattice generator. -/
theorem thirdKindCoefficient_add_one (τ P Q z : ℂ) :
    thirdKindCoefficient τ P Q (z + 1) =
      thirdKindCoefficient τ P Q z := by
  unfold thirdKindCoefficient
  rw [markedLogSlope_add_one, markedLogSlope_add_one]

/-- Exact periodicity for the second generator; the two nonconstant
quasi-period defects cancel rather than being assumed equal to zero. -/
theorem thirdKindCoefficient_add_tau (τ P Q z : ℂ)
    (hP : markedTheta τ P z ≠ 0)
    (hQ : markedTheta τ Q z ≠ 0) :
    thirdKindCoefficient τ P Q (z + τ) =
      thirdKindCoefficient τ P Q z := by
  unfold thirdKindCoefficient
  rw [markedLogSlope_add_tau τ P z hP,
    markedLogSlope_add_tau τ Q z hQ]
  ring

/-- Scale to A-period-1 residue convention used for the new normalized
holomorphic differential after nonseparating plumbing. -/
def normalizedThirdKindCoefficient (τ P Q z : ℂ) : ℂ :=
  thirdKindCoefficient τ P Q z / (2 * (Real.pi : ℂ) * Complex.I)

theorem normalizedThirdKindCoefficient_add_one (τ P Q z : ℂ) :
    normalizedThirdKindCoefficient τ P Q (z + 1) =
      normalizedThirdKindCoefficient τ P Q z := by
  simp only [normalizedThirdKindCoefficient, thirdKindCoefficient_add_one]

theorem normalizedThirdKindCoefficient_add_tau (τ P Q z : ℂ)
    (hP : markedTheta τ P z ≠ 0)
    (hQ : markedTheta τ Q z ≠ 0) :
    normalizedThirdKindCoefficient τ P Q (z + τ) =
      normalizedThirdKindCoefficient τ P Q z := by
  rw [normalizedThirdKindCoefficient, normalizedThirdKindCoefficient,
    thirdKindCoefficient_add_tau τ P Q z hP hQ]

end ArithCoh.Jorgenson.ForwardElliptic
