import RequestProject.Faltings.Calculus.DivisorZetaThetaMellinEntireTail
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Faltings 1984 Z07, p.421: CLOSE regularity of the actual large-t theta tail

The prior DivisorZetaThetaMellinEntireTail source derived
complex holomorphy of the large-t theta Mellin transform from
ONE remaining local-integrability input. This module derives
that input from the genuine Gaussian lattice theta definition:

* On every half-line t>=a>0, the Gaussian series is
  dominated termwise by the summable lattice Gaussian at a,
  using the pinned ZLattice inverse-power machinery.
  Thus the pinned Mathlib `continuousOn_tsum` theorem
  gives ACTUAL theta continuity on t>=a.
* Varying a=t/2 yields continuity for EVERY t>0.
* The resulting complex-valued theta is locally integrable
  on t>0; multiplying by the measurable cutoff 1_{t>=1}
  preserves local integrability.
* The previous exponentially decaying theta-tail Mellin
  theorem now gives a holomorphic function on ALL of C,
  with NO hLocal, hTail, or desired pole as a premise.

This is a genuine analytic predecessor of the theta/Mellin
regular part, but not the entire original Epstein zeta:
the small-t theta inversion on non-diagonal unit-reduced
K-lattices, positive residue, and original Green comparison
remain independent unproved tasks.

Verified: `lake build` exit 0 on the pinned toolchain, with no
sorry/admit/axiom/unsafe/native_decide.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology MeasureTheory
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L]

/-- Continuous theta on every t>=a>0 via an actual
normally convergent series and its genuine summable Gaussian
majorant. No continuity of theta is hypothesized. -/
theorem nonzeroLatticeThetaReal_continuousOn_Ici
    (a : ℝ) (ha : 0 < a) :
    ContinuousOn (nonzeroLatticeThetaReal L) (Set.Ici a) := by
  have hDom : Summable (fun v : {v:L // v ≠ 0} =>
      Real.exp (-Real.pi*a*‖v.val‖^2)) := by
    have hh := (class_gaussian_summable_on_discrete_ZLattice
      L (Real.pi*a) (mul_pos Real.pi_pos ha)).subtype
        (fun v : L => v ≠ 0)
    have heq : (fun v : {v:L // v ≠ 0} =>
        Real.exp (-Real.pi*a*‖v.val‖^2)) =
        (fun v : {v:L // v ≠ 0} =>
          Real.exp (-(Real.pi*a)*‖v.val‖^2)) := by
      funext v
      congr 1
      ring
    rw [heq]
    exact hh
  unfold nonzeroLatticeThetaReal
  apply continuousOn_tsum
    (u := fun v : {v:L // v ≠ 0} =>
      Real.exp (-Real.pi*a*‖v.val‖^2))
  · intro v
    fun_prop
  · exact hDom
  · intro v t ht
    have hPos : 0 ≤ Real.pi*‖v.val‖^2 := by positivity
    have hPow :
        -Real.pi*t*‖v.val‖^2 ≤
        -Real.pi*a*‖v.val‖^2 := by
      nlinarith [mul_nonneg hPos (sub_nonneg.mpr ht)]
    have hExp := Real.exp_le_exp.mpr hPow
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le] using hExp

/-- The original nonzero lattice Gaussian theta is continuous
throughout t>0, even though it generally diverges at t=0.
The radius a=t/2 is LOCAL, so there is no invalid uniform
summation bound as t approaches 0. -/
theorem nonzeroLatticeThetaReal_continuousOn_Ioi :
    ContinuousOn (nonzeroLatticeThetaReal L)
      (Set.Ioi (0:ℝ)) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have htpos : 0 < t := ht
  let a : ℝ := t/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hcont := nonzeroLatticeThetaReal_continuousOn_Ici L a ha
  exact hcont.continuousAt (Ici_mem_nhds hat)

/-- Local integrability of the TRUE complex theta series
and its 1_{t>=1} cutoff. Both are derived from the
actual normal-convergence theorem, not assumed by the
Mellin or zeta endpoint. -/
theorem nonzeroLatticeThetaLargeTail_locallyIntegrable :
    LocallyIntegrableOn (nonzeroLatticeThetaLargeTail L)
      (Set.Ioi (0:ℝ)) := by
  have hContinuous :
      ContinuousOn
        (fun t : ℝ => (nonzeroLatticeThetaReal L t : ℂ))
        (Set.Ioi (0:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (nonzeroLatticeThetaReal_continuousOn_Ioi L)
  have hLocal :
      LocallyIntegrableOn
        (fun t : ℝ => (nonzeroLatticeThetaReal L t : ℂ))
        (Set.Ioi (0:ℝ)) :=
    hContinuous.locallyIntegrableOn measurableSet_Ioi
  have hCutoff :
      nonzeroLatticeThetaLargeTail L =
        Set.indicator (Set.Ici (1:ℝ))
          (fun t : ℝ => (nonzeroLatticeThetaReal L t : ℂ)) := by
    funext t
    by_cases ht : 1 ≤ t
    · simp [nonzeroLatticeThetaLargeTail, Set.indicator, ht]
    · simp [nonzeroLatticeThetaLargeTail, Set.indicator, ht]
  rw [hCutoff]
  intro t ht
  obtain ⟨s, hs, hIntegrable⟩ := hLocal t ht
  exact ⟨s, hs, hIntegrable.indicator measurableSet_Ici⟩

/-- The large-t theta/Mellin tail for an ACTUAL discrete
real integral lattice is an ENTIRE function of z, as an
unconditional conclusion of the Gaussian series and
discreteness. In particular it is regular at z=N/2,
with no hRegular, hTop, hLocal, hPole premises.

This discharges the original Mellin large-tail analytic
regularity producer of Z07 on the full lattice. It is not
yet the GREEN-weighted or K-unit-quotient series. -/
theorem nonzeroLatticeThetaLargeTail_Mellin_entire_actual :
    Differentiable ℂ (mellin (nonzeroLatticeThetaLargeTail L)) := by
  exact nonzeroLatticeThetaLargeTail_Mellin_entire
    L (nonzeroLatticeThetaLargeTail_locallyIntegrable L)

end ArithCoh.Faltings.Calculus
