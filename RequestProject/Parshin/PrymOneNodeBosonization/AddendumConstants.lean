import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Wentworth's addendum: deductions from insertion and Fay relations.

These are logarithms of positive spectral/theta quantities. The individual
insertion, Fay, and spin identities remain explicit analytic inputs. No
spectral operator or Riemann zeta derivative is constructed here. The
closed insertion formula is derived from the base and successor relations;
the comparison constant is derived from the individual Fay/spin equations.
Two printed equations are checked against their
preceding identities: (9) needs lambda^(-1/2), and Proposition 3.3 needs
4(g+1), as in its proof, rather than the printed 4*pi*(g+1).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymOneNodeBosonization

/-- Repeated insertion determines the constants above degree g from the
single acyclic insertion and the individual successor relations. -/
theorem epsilon_log_from_insertions (epsilon : ℕ → ℝ) (g : ℕ) (p : ℝ)
    (hbase : epsilon g = -p)
    (hstep : ∀ n : ℕ, epsilon (g + n + 1) = epsilon (g + n) - p)
    (n : ℕ) : epsilon (g + n) = -((n : ℝ) + 1) * p := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hs := hstep n
    rw [Nat.cast_succ]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
      (show epsilon (g + n + 1) = -((n : ℝ) + 1 + 1) * p by linarith)

/-- In genus three the degree-four coefficient is obtained by one
insertion; it is not an independently assumed normalization. -/
theorem genus_three_epsilon_four (epsilon : ℕ → ℝ) (p : ℝ)
    (hbase : epsilon 3 = -p)
    (hstep : ∀ n : ℕ, epsilon (3 + n + 1) = epsilon (3 + n) - p) :
    epsilon 4 = -2 * p := by
  have h := epsilon_log_from_insertions epsilon 3 p hbase hstep 1
  norm_num at h
  linarith

/-- The scalar Fay constant follows from the c1 relation, c0=delta_g*c1,
and the two descriptions of kappa_(g,2). All quantities here are logs. -/
theorem fay_delta_log_from_relations
    (g p cg lambdaLog c0Log c1Log deltaLog epsilonLog kappaLog : ℝ)
    (hc1 : c1Log = cg / 12 - lambdaLog / 2)
    (hc0 : c0Log = deltaLog + c1Log)
    (hkappa : kappaLog = 2 * p + 2 * c0Log + lambdaLog)
    (hfay : kappaLog = epsilonLog + 3 * deltaLog)
    (hepsilon : epsilonLog = (1 - g) * p) :
    deltaLog = (g + 1) * p + cg / 6 := by
  nlinarith

/-- Spin bosonization determines the Deligne constant after the Fay
constants have been evaluated. This is the identity used in the proof
of Proposition 3.3, without the extra pi in its displayed statement. -/
theorem deligne_relation_from_fay
    (g p cg lambdaLog c0Log c1Log deltaLog torsionLog thetaLog a : ℝ)
    (hc1 : c1Log = cg / 12 - lambdaLog / 2)
    (hc0 : c0Log = deltaLog + c1Log)
    (hdelta : deltaLog = (g + 1) * p + cg / 6)
    (htorsion : torsionLog = c0Log + thetaLog)
    (hspin : -a / 4 = torsionLog + lambdaLog / 2 - thetaLog) :
    a + cg + 4 * (g + 1) * p = 0 := by
  nlinarith

/-- The value z is an explicitly supplied zeta derivative; this definition
asserts nothing about constructing zeta or its derivative. -/
def wentworthGenusConstant (g z p logTwo : ℝ) : ℝ :=
  (1 - g) * (-24 * z + 1 - 6 * p - 2 * logTwo) + g * (-8 * p)

/-- Fixed genus constants agree after the sign convention in Definition
3.2. The genus factorization is a deduction from the preceding relation. -/
theorem deligne_genus_factorization (g z p logTwo a : ℝ)
    (h : a + wentworthGenusConstant g z p logTwo + 4 * (g + 1) * p = 0) :
    a = (1 - g) * (24 * z - 1 + 2 * logTwo + 2 * p) := by
  unfold wentworthGenusConstant at h
  nlinarith

/-- Reading both square-root exponents in the printed equation (9)
literally forces lambda=1. The preceding squared identity instead has
lambda^(-1). This records the inconsistency without assuming a family
whose scalar determinant is nonconstant. -/
theorem both_fay_exponents_force_lambda_one (C A lambda : ℝ)
    (hA : 0 < A) (hlambda : 0 < lambda)
    (hnegative : C ^ 2 * lambda = A)
    (hpositive : C ^ 2 = A * lambda) : lambda = 1 := by
  have hh := congrArg (fun x : ℝ => x * lambda) hpositive
  change C ^ 2 * lambda = (A * lambda) * lambda at hh
  rw [hnegative] at hh
  have hfactor : A * (lambda ^ 2 - 1) = 0 := by nlinarith [hh]
  have hs : lambda ^ 2 - 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left hA.ne'
  have hf : (lambda - 1) * (lambda + 1) = 0 := by nlinarith only [hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith))

/-- A general check on the extra factor in the displayed Proposition 3.3.
The proof's coefficient and the printed coefficient can agree only if
the extra factor is one, when the common factor is nonzero. -/
theorem both_deligne_coefficients_force_scale_one
    (a cg common scale : ℝ) (hcommon : common ≠ 0)
    (hcorrect : a + cg + common = 0)
    (hprinted : a + cg + scale * common = 0) : scale = 1 := by
  have h : (scale - 1) * common = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hcommon)

end ArithCoh.Parshin.PrymOneNodeBosonization
