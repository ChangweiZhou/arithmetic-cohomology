module

public import RequestProject.Faltings.Calculus.DivisorZetaLatticeThetaTail
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: the ACTUAL lattice theta Mellin tail is entire

Previously the residue theorem assumed that the regularized
theta Mellin tail has a finite limit at the critical exponent.
That regularity is an OUTPUT of Mathlib's complex Mellin
differentiability theorem, once its original theta kernel is
shown to decay exponentially at infinity and to be locally
integrable.

The new LatticeThetaTail module proves
  Θ_L(t) <= Θ_L(1)*exp(-a*(t-1)) for t>=1
for a GENUINE discrete Z-lattice L, with a>0 derived
from the shortest nonzero lattice vector. No hTail or
postulated theta asymptotic is used.

Define the large-t cutoff F(t)=Θ_L(t) if t>=1 and zero
otherwise. We derive:
  (a) F =O[atTop] exp(-a*t),
  (b) F =O[nhdsGT 0] t^(-b) for EVERY b, since F=0
      on 0<t<1,
  (c) under LOCAL integrability of F on t>0,
      z ↦ mellin(F,z) is complex differentiable for ALL z.

This is actual analytic regularity, not a residue hypothesis.
The sole remaining predecessor in (c) is local integrability
across t=1 (obtainable from compact-uniform convergence/
continuity of the original Gaussian lattice theta series).
It does NOT construct the small-t theta transformation or
the original number-field reduced K-unit quotient, and
therefore does not yet prove the original Z07 residue.

All Lean declarations remain source-level WIP, not compiled.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics MeasureTheory
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L]

/-- The regularized theta tail entering the theta/Mellin
decomposition; the nonzero lattice vector series is already
defined from real exponentials, not a synthetic theta value. -/
noncomputable def nonzeroLatticeThetaLargeTail (t : ℝ) : ℂ :=
  if 1 ≤ t then (nonzeroLatticeThetaReal L t : ℂ) else 0

/-- The actual theta tail is ZERO in a punctured neighborhood of
0, so its Mellin weight has no small-t obstruction for ANY
complex exponent. This is proved from the cutoff definition. -/
theorem nonzeroLatticeThetaLargeTail_isBigO_at_zero
    (b : ℝ) :
    nonzeroLatticeThetaLargeTail L =O[𝓝[>] (0:ℝ)]
       (fun t : ℝ => t ^ (-b)) := by
  have hZero : nonzeroLatticeThetaLargeTail L
      =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (0:ℂ)) := by
    filter_upwards
      [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
      with t ht
    simp only [nonzeroLatticeThetaLargeTail,
      if_neg (not_le.mpr ht.2)]
  exact (isBigO_zero _ _).congr' hZero.symm EventuallyEq.rfl

/-- The actual shortest-vector exponential estimate yields a
BIG-O EXPONENTIAL decay at infinity, with no hTop assumption. -/
theorem nonzeroLatticeThetaLargeTail_isBigO_atTop :
    ∃ a : ℝ, 0 < a ∧
      nonzeroLatticeThetaLargeTail L =O[atTop]
        (fun t : ℝ => Real.exp (-a*t)) := by
  obtain ⟨m, hm, hDecay⟩ :=
    nonzeroLatticeThetaReal_exponential_tail L
  let a : ℝ := Real.pi*m^2
  have ha : 0 < a := by dsimp [a]; positivity
  let C : ℝ := nonzeroLatticeThetaReal L 1 * Real.exp a
  have hNonneg (t : ℝ) :
      0 ≤ nonzeroLatticeThetaReal L t := by
    unfold nonzeroLatticeThetaReal
    exact tsum_nonneg (fun v => (Real.exp_pos _).le)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (hNonneg 1) (Real.exp_pos _).le
  refine ⟨a, ha, ?_⟩
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hBound := hDecay t ht
  have hExp :
      nonzeroLatticeThetaReal L 1 *
        Real.exp (-Real.pi*m^2*(t-1)) =
      C * Real.exp (-a*t) := by
    dsimp [C,a]
    rw [mul_assoc (nonzeroLatticeThetaReal L 1), ← Real.exp_add]
    congr 1
    congr 1
    ring
  have hReal : nonzeroLatticeThetaReal L t ≤
      C * Real.exp (-a*t) := by
    calc
      _ ≤ nonzeroLatticeThetaReal L 1 *
        Real.exp (-Real.pi*m^2*(t-1)) := hBound
      _ = _ := hExp
  have hNonnegT : 0 ≤ nonzeroLatticeThetaReal L t :=
    hNonneg t
  have hExpNonneg : 0 ≤ Real.exp (-a*t) :=
    (Real.exp_pos _).le
  change ‖nonzeroLatticeThetaLargeTail L t‖ ≤
    C * ‖Real.exp (-a*t)‖
  unfold nonzeroLatticeThetaLargeTail
  rw [if_pos ht]
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hNonnegT,
    abs_of_nonneg hExpNonneg] using hReal

/-- A substantial analytic predecessor of Z07:
the large-t theta Mellin tail is HOLOMORPHIC in ALL complex
parameters, once its explicitly isolated local integrability
at the cutoff t=1 is supplied.

The proof derives the large-t exponential and small-t
vanishing conditions and invokes pinned Mathlib's general
Mellin holomorphy theorem. There is no assumption of
a zeta pole or Mellin regularity. -/
theorem nonzeroLatticeThetaLargeTail_Mellin_entire
    (hLocal : LocallyIntegrableOn
      (nonzeroLatticeThetaLargeTail L) (Set.Ioi (0:ℝ))) :
    Differentiable ℂ (mellin (nonzeroLatticeThetaLargeTail L)) := by
  obtain ⟨a, ha, hTop⟩ :=
    nonzeroLatticeThetaLargeTail_isBigO_atTop L
  intro z
  have hBot :=
    nonzeroLatticeThetaLargeTail_isBigO_at_zero L (z.re-1)
  exact mellin_differentiableAt_of_isBigO_rpow_exp
    ha hLocal hTop hBot (by linarith)

end ArithCoh.Faltings.Calculus
