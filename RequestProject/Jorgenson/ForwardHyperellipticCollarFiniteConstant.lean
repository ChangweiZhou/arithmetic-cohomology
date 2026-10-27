module

public import RequestProject.Jorgenson.ForwardHyperellipticCentralAPeriodAnchor
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# TRUE genus-two elliptic-normalization plumbing collar: exact finite term

The original C_t curve has g(x) = 1/sqrt((1-x²)(4-x²)).
The constant term of the actual logarithmic collar integral can be
evaluated in CLOSED FORM, rather than inserted as the earlier
0.76506769... numerical value.

Putting u=x² and
  A(u)=sqrt(4-u), B(u)=2*sqrt(1-u),
the substitution r=sqrt((1-u)/(4-u)) makes the uncorrected
collar primitive

  integral_(u..1) dv/[v sqrt((1-v)(4-v))]
       = (1/2) log ((A(u)+B(u))/(A(u)-B(u)).

Subtracting the local divergent (1/2)log(1/u) and then restoring
the dx/x factor gives the exact RENORMALIZED expression

  (1/4) log( (A(u)+B(u))²/3 ),

whose value at u=0 is (1/4)log(16/3).

The original I_0(t) includes (1/2)log 2 from
arcosh(eps/sqrt t), so its exact holomorphic finite value is

  H(0) = (1/2)log 2 + (1/4)log(16/3)
       = (1/4)log(64/3).

The source below proves the EXACT algebraic/rationalized cutoff
identity, its nonzero domain and its finite endpoint. The
change-of-variables and endpoint integration behind the displayed
primitive is independently proved mathematically in the companion
report but is not silently claimed as an already-compiled Lean
integral theorem. No new branch, Lean build or CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def collarRootA (u : ℝ) : ℝ := Real.sqrt (4 - u)
def collarRootB (u : ℝ) : ℝ := 2 * Real.sqrt (1 - u)

theorem collarRootA_sq (u : ℝ) (hu : u ≤ 1) :
    collarRootA u ^ 2 = 4 - u := by
  unfold collarRootA
  rw [Real.sq_sqrt (by linarith)]

theorem collarRootB_sq (u : ℝ) (hu : u ≤ 1) :
    collarRootB u ^ 2 = 4 * (1 - u) := by
  unfold collarRootB
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- Rationalization of the original normalization quartic's
two singular branch-point square roots. -/
theorem collarRoot_difference_sq (u : ℝ) (hu : u ≤ 1) :
    collarRootA u ^ 2 - collarRootB u ^ 2 = 3 * u := by
  rw [collarRootA_sq u hu, collarRootB_sq u hu]
  ring

theorem collarRoot_sum_pos (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    0 < collarRootA u + collarRootB u := by
  have ha : 0 < collarRootA u :=
    Real.sqrt_pos.mpr (by linarith)
  have hb : 0 ≤ collarRootB u := by
    unfold collarRootB
    positivity
  linarith

theorem collarRoot_difference_pos (u : ℝ) (hu0 : 0 < u)
    (hu1 : u ≤ 1) :
    0 < collarRootA u - collarRootB u := by
  have hd := collarRoot_difference_sq u hu1
  have hs := collarRoot_sum_pos u hu0.le hu1
  have hp : 0 < 3 * u := by positivity
  nlinarith

/-- EXACT finite-cutoff identity, not an asymptotic assumption:
  u * (A+B)/(A-B) = (A+B)²/3.
This removes the apparent divergence at u=0. -/
theorem collarRenormalizedRatio_identity (u : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * ((collarRootA u + collarRootB u) /
       (collarRootA u - collarRootB u)) =
      (collarRootA u + collarRootB u) ^ 2 / 3 := by
  have hden := (collarRoot_difference_pos u hu0 hu1).ne'
  have hid := collarRoot_difference_sq u hu1
  field_simp [hden]
  first
    | linear_combination (collarRootA u + collarRootB u) * hid
    | linear_combination (-(collarRootA u + collarRootB u)) * hid

/-- The analytic expression to which the renormalized logarithmic
integral extends at the central node. -/
def collarRenormalizedFinitePart (u : ℝ) : ℝ :=
  Real.log ((collarRootA u + collarRootB u) ^ 2 / 3) / 4

theorem collarRenormalizedFinitePart_eq_cutoff (u : ℝ)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    collarRenormalizedFinitePart u =
      Real.log
        (u * ((collarRootA u + collarRootB u) /
          (collarRootA u - collarRootB u))) / 4 := by
  rw [collarRenormalizedRatio_identity u hu0 hu1]
  rfl

/-- Exact central finite constant of the regularized quartic
collar, rather than a decimal fitting. -/
theorem collarRenormalizedFinitePart_zero :
    collarRenormalizedFinitePart 0 = Real.log (16 / 3) / 4 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [collarRenormalizedFinitePart,
    collarRootA, collarRootB, h4]

/-- The central cutoff expression is continuous after
rationalization, so its limit is fixed uniquely. -/
theorem collarRenormalizedFinitePart_tendsto_zero :
    Filter.Tendsto collarRenormalizedFinitePart
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (Real.log (16 / 3) / 4)) := by
  have hcont : ContinuousAt collarRenormalizedFinitePart 0 := by
    unfold collarRenormalizedFinitePart collarRootA collarRootB
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hin : ContinuousAt
        (fun u : ℝ => (Real.sqrt (4 - u) + 2 * Real.sqrt (1 - u)) ^ 2 / 3) 0 := by
      fun_prop
    exact (hin.log (by norm_num [h4])).div_const 4
  simpa [collarRenormalizedFinitePart_zero] using
    hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Exactly evaluated local H(0) for the original central
hyperelliptic B-cycle collar, prior to the global A-basis correction. -/
def originalCollarFiniteConstant : ℝ :=
  Real.log 2 / 2 + collarRenormalizedFinitePart 0

theorem originalCollarFiniteConstant_eq_log64div3 :
    originalCollarFiniteConstant = Real.log (64 / 3) / 4 := by
  rw [originalCollarFiniteConstant,
    collarRenormalizedFinitePart_zero]
  have h : Real.log (64 / 3) =
      2 * Real.log 2 + Real.log (16 / 3) := by
    have h4 : (64 / 3 : ℝ) = 4 * (16 / 3) := by ring
    rw [h4, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (16 / 3 : ℝ) ≠ 0)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [h]
  ring

end ArithCoh.Jorgenson.ForwardHyperelliptic
