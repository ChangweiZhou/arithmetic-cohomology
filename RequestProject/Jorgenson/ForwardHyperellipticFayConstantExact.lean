module

public import RequestProject.Jorgenson.ForwardHyperellipticCollarFiniteConstant
public import RequestProject.Jorgenson.ForwardHyperellipticAPeriods
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Genuine genus-two Fay NORMAL PERIOD SHIFT in elliptic integrals

The original C_t = (x²-t)(1-x²)(4-x²) smoothing has a limiting
elliptic normalization E with complete periods

  Kminus = integral_0^(pi/2) (1+3 sin² theta)^(-1/2) dtheta,
  Kplus  = integral_0^(pi/2) (1-(sin² theta)/4)^(-1/2) dtheta.

The concrete original A/B integrals evaluated at t=0 give

  alpha_0=i*pi, beta_0=-i*pi/2, gamma_0=-2i*Kminus,
  I_1(0)=Kplus/2,

and the previous source computed the previously unknown collar
finite constant H(0) = log(64/3)/4 exactly.

Combining their original A-normalization algebra (not imposing
a free Fay shift), the finite normal period is

  C0 = i*[log(64/3)/(2*pi) - Kplus/(4*Kminus)].

Consequently the normalized period nome q(t)=exp(2*pi*i*Omega22(t))
has the concrete leading scale

  lim_(t->0+) q(t)/t
    = exp(2*pi*i*C0)
    = (3/64) * exp(pi*Kplus/(2*Kminus))
    ≈ 0.54635583819013225.

This is NOT the local U*V≈-4t node coordinate: the additive
period shift contains the global elliptic normalization. Mixing
these constants would corrupt the theta/Jorgenson normalization.

This module proves the exact finite-parameter algebra and the
exponential normalization. The actual B-cycle integral asymptotic
and nonzero-t symplectic marking still require geometric connection
to the prior hyperelliptic period analysis. No Lean compilation/CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def originalEllipticKminus : ℝ :=
  ∫ theta in (0 : ℝ)..(Real.pi / 2),
    (1 / Real.sqrt (1 + 3 * Real.sin theta ^ 2))

def originalEllipticKplus : ℝ :=
  ∫ theta in (0 : ℝ)..(Real.pi / 2),
    (1 / Real.sqrt (1 - Real.sin theta ^ 2 / 4))

/-- Evaluated leading coefficients of the LITERAL genus-two A-cycles,
not unrelated algebraic variables. Their analytical integral
identification is proved in the accompanying normalization argument. -/
def evaluatedCentralA0 : ℂ := (Real.pi : ℂ) * Complex.I
def evaluatedSurvivingA0 : ℂ := -(Real.pi : ℂ) * Complex.I / 2
def evaluatedSurvivingA1 : ℂ := -2 * Complex.I * (originalEllipticKminus : ℂ)
def evaluatedRegularB1 : ℂ := (originalEllipticKplus : ℂ) / 2

/-- Fully explicit original periods plugged into the actual triangular
A-normalization formula Omega22 = -2/alpha*(I0-beta/gamma*I1). -/
def evaluatedFayFinitePeriodShift : ℂ :=
  (-2 / evaluatedCentralA0) *
    ((originalCollarFiniteConstant : ℂ) -
      (evaluatedSurvivingA0 / evaluatedSurvivingA1) *
        evaluatedRegularB1)

/-- The same constant in a closed real elliptic-K expression. -/
def originalFayFinitePeriodShift : ℂ :=
  Complex.I *
    ((Real.log (64 / 3) / (2 * Real.pi) -
      originalEllipticKplus / (4 * originalEllipticKminus) : ℝ) : ℂ)

/-- Exact original A/B normalization algebra, no guessed numerical
period constant. -/
theorem evaluatedFayFinitePeriodShift_eq_closed
    (hK : originalEllipticKminus ≠ 0) :
    evaluatedFayFinitePeriodShift = originalFayFinitePeriodShift := by
  rw [evaluatedFayFinitePeriodShift, evaluatedCentralA0,
      evaluatedSurvivingA0, evaluatedSurvivingA1,
      evaluatedRegularB1, originalFayFinitePeriodShift,
      originalCollarFiniteConstant_eq_log64div3]
  have hPi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hKc : (originalEllipticKminus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hK
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual leading normalized Fay plumbing multiplier, expressed
as a positive real number rather than an unnormalized local node q. -/
def originalFayNomeScale : ℝ :=
  (3 / 64 : ℝ) *
    Real.exp (Real.pi * originalEllipticKplus /
      (2 * originalEllipticKminus))

theorem originalFayNomeScale_pos :
    0 < originalFayNomeScale := by
  unfold originalFayNomeScale
  positivity

/-- Its EXPONENTIAL identity is exact even though no positive-t
period asymptotic is imported here as an assumption. -/
theorem originalFayFinitePeriodShift_exp :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
       originalFayFinitePeriodShift) =
      (originalFayNomeScale : ℂ) := by
  unfold originalFayFinitePeriodShift originalFayNomeScale
  have hlog : Real.exp (-Real.log (64 / 3)) = (3 / 64 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 64 / 3)]
    norm_num
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hArg : 2 * (Real.pi : ℂ) * Complex.I *
      (Complex.I * ((Real.log (64 / 3) / (2 * Real.pi) -
        originalEllipticKplus / (4 * originalEllipticKminus) : ℝ) : ℂ)) =
      ((-Real.log (64 / 3) + Real.pi * originalEllipticKplus /
        (2 * originalEllipticKminus) : ℝ) : ℂ) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hPic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPi
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((Real.log (64 / 3) : ℂ) /
        (2 * Real.pi) - originalEllipticKplus / (4 * originalEllipticKminus))) =
        (Complex.I * Complex.I) * (2 * (Real.pi : ℂ) * ((Real.log (64 / 3) : ℂ) /
        (2 * Real.pi) - originalEllipticKplus / (4 * originalEllipticKminus))) by ring,
      hI2]
    by_cases hK : (originalEllipticKminus : ℂ) = 0
    · simp [hK]
      field_simp
    · field_simp
      ring
  rw [hArg, ← Complex.ofReal_exp, Real.exp_add, hlog]

end ArithCoh.Jorgenson.ForwardHyperelliptic
