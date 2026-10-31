module

public import RequestProject.Faltings.Calculus.DivisorZetaActualLatticeMellin
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: exponential decay of actual lattice theta tails

The Mellin decomposition of the Epstein series requires the tails
of theta(t)-1 on t>=1 to be REGULAR. Rather than assume this as an
abstract hTail, we first prove a dimension-independent EXPONENTIAL
DECAY BOUND for the actual nonzero Gaussian theta series of a
discrete Z-submodule L in a finite-dimensional normed real vector
space.

1. Discreteness of L implies there is a genuine m>0 with
   ||v|| >= m for EVERY nonzero integral lattice point v.
2. For t>=1, compare each Gaussian term with the t=1 term:
   exp(-pi*t*||v||^2) <= exp(-pi*m^2*(t-1))*
                            exp(-pi*||v||^2).
3. Both Gaussian theta series are summable from the
   existing pinned ZLattice inverse-power machinery.
   Taking tsum yields
   Θ_L(t) <= Θ_L(1)*exp(-pi*m^2*(t-1)).

The decay constant depends on the genuine lattice (as it should),
but no Mellin residue or theta tail estimate is a hypothesis.

The subsequent source task is to prove integrability/holomorphy
of the normalized Mellin tail t^(z-1)*Θ_L(t) on [1,∞)
for z near rank(L)/2, using this exponential decay, and to
derive the small-t theta transformation on the original
non-diagonal unit-reduced section lattice.

This file is an uncompiled WIP mathematical producer.
-/

set_option autoImplicit false
noncomputable section
open Metric Set
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L]

/-- Discreteness supplies a REAL positive shortest-vector lower
bound. This is proved using an open ball around 0 containing no
other integral lattice point; no assumed minimum height or
lattice packing number is needed. -/
theorem discrete_ZLattice_exists_positive_minimum_norm :
    ∃ m : ℝ, 0 < m ∧
      ∀ v : L, v ≠ 0 → m ≤ ‖v‖ := by
  have hopen : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨m, hm, hball⟩ :=
    Metric.isOpen_iff.mp hopen (0:L) (by simp)
  refine ⟨m, hm, ?_⟩
  intro v hv
  by_contra h
  have hvsmall : ‖v‖ < m := lt_of_not_ge h
  have hvball : v ∈ Metric.ball (0:L) m := by
    apply Metric.mem_ball.mpr
    simpa only [dist_comm, dist_zero_right] using hvsmall
  have hzero : v = 0 := by
    have : v ∈ ({0}:Set L) := hball hvball
    simpa only [Set.mem_singleton_iff] using this
  exact hv hzero

/-- Genuine real theta of NONZERO lattice vectors.
This is the real version of nonzeroLatticeGaussianTheta
used in the pinned Mathlib Mellin theorem. -/
noncomputable def nonzeroLatticeThetaReal (t : ℝ) : ℝ :=
    ∑' v : {v:L // v ≠ 0},
      Real.exp (-Real.pi*t*‖v.val‖^2)

/-- Pointwise Gaussian tail estimate with the SHORTEST-VECTOR
constant m extracted from the actual discrete topology. -/
theorem discreteLattice_gaussian_tail_pointwise
    (m t : ℝ) (hm : 0 < m) (ht : 1 ≤ t)
    (hMin : ∀ v : L, v ≠ 0 → m ≤ ‖v‖)
    (v : {v:L // v ≠ 0}) :
    Real.exp (-Real.pi*t*‖v.val‖^2) ≤
      Real.exp (-Real.pi*m^2*(t-1))*
      Real.exp (-Real.pi*‖v.val‖^2) := by
  have hnorm := hMin v.val v.property
  have hnormSq : m^2 ≤ ‖v.val‖^2 := by
    nlinarith [sq_nonneg (‖v.val‖-m)]
  have hnonneg : 0 ≤ Real.pi*(t-1) :=
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)
  have hh := mul_le_mul_of_nonneg_left hnormSq hnonneg
  have hExponent :
      -Real.pi*t*‖v.val‖^2 ≤
        -Real.pi*m^2*(t-1)-Real.pi*‖v.val‖^2 := by
    nlinarith [hh]
  calc
    Real.exp (-Real.pi*t*‖v.val‖^2) ≤
      Real.exp (-Real.pi*m^2*(t-1)-Real.pi*‖v.val‖^2) :=
        Real.exp_le_exp.mpr hExponent
    _ = Real.exp (-Real.pi*m^2*(t-1)+(-Real.pi*‖v.val‖^2)) := by
      congr 1
      ring
    _ = Real.exp (-Real.pi*m^2*(t-1))*
        Real.exp (-Real.pi*‖v.val‖^2) :=
      Real.exp_add _ _

/-- The actual nonzero theta series decays EXPONENTIALLY in t,
not merely polynomially, for every t>=1.
The summation bound is derived from a genuinely summable
Gaussian lattice series; it is not an hTail assumption. -/
theorem nonzeroLatticeThetaReal_exponential_tail :
    ∃ m : ℝ, 0 < m ∧
      ∀ t : ℝ, 1 ≤ t →
        nonzeroLatticeThetaReal L t ≤
          nonzeroLatticeThetaReal L 1 *
            Real.exp (-Real.pi*m^2*(t-1)) := by
  obtain ⟨m, hm, hMin⟩ :=
    discrete_ZLattice_exists_positive_minimum_norm L
  refine ⟨m, hm, ?_⟩
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hSeries : Summable (fun v : {v:L // v ≠ 0} =>
      Real.exp (-Real.pi*t*‖v.val‖^2)) := by
    have ha : 0 < Real.pi*t := mul_pos Real.pi_pos htpos
    have hh := class_gaussian_summable_on_discrete_ZLattice
      L (Real.pi*t) ha
    refine (hh.comp_injective Subtype.val_injective).congr (fun v => ?_)
    simp only [Function.comp_apply]
    ring_nf
  have hBase : Summable (fun v : {v:L // v ≠ 0} =>
      Real.exp (-Real.pi*‖v.val‖^2)) := by
    have hh := class_gaussian_summable_on_discrete_ZLattice
      L Real.pi Real.pi_pos
    exact (hh.comp_injective Subtype.val_injective).congr (fun v => rfl)
  let C : ℝ := Real.exp (-Real.pi*m^2*(t-1))
  have hMajor : Summable (fun v : {v:L // v ≠ 0} =>
      C*Real.exp (-Real.pi*‖v.val‖^2)) :=
    hBase.mul_left C
  have hTerm (v : {v:L // v ≠ 0}) :
      Real.exp (-Real.pi*t*‖v.val‖^2) ≤
        C*Real.exp (-Real.pi*‖v.val‖^2) :=
    discreteLattice_gaussian_tail_pointwise L
      m t hm ht hMin v
  have hGlobal := hSeries.tsum_le_tsum hTerm hMajor
  have hEq : (∑' v : {v:L // v ≠ 0}, C*Real.exp (-Real.pi*‖v.val‖^2)) =
      nonzeroLatticeThetaReal L 1 * C := by
    unfold nonzeroLatticeThetaReal
    rw [tsum_mul_left, mul_comm]
    simp only [mul_one]
  calc nonzeroLatticeThetaReal L t =
        ∑' v : {v:L // v ≠ 0}, Real.exp (-Real.pi*t*‖v.val‖^2) := rfl
    _ ≤ _ := hGlobal
    _ = _ := hEq

end ArithCoh.Faltings.Calculus
