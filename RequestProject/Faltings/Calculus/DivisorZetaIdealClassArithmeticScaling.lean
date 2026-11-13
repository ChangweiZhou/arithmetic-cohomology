module

public import RequestProject.Faltings.Calculus.DivisorZetaIdealClassResidue
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 §8 p.421: genuine ideal-class zeta at the ARITHMETIC abscissa

The pinned Mathlib fixed-ideal-class counting asymptotic and its
nonnegative-coefficient L-series theorem give a positive pole
of the ACTUAL ideal-class Dirichlet zeta at t=1. The companion
IdealClassResidue file constructs this series and derives the pole.

Here we implement the ORIGINAL arithmetic divisor parameter
t=r*s (r>0), and deduce a pole at s=1/r with residue R_{K,C}/r.
This is a true source-specific positive pole for *every* number
field and *every* ideal class, not a conditional reuse of Poisson,
not merely a Q-rank-one model, and no positive residue hypothesis.

The result is an honest rank-one ideal-class model; the original
curve-theoretic higher-rank H⁰ and Green divisor weights must still
be compared separately. The right-hand pole is not the same as
full complex meromorphic continuation.

Uncompiled WIP; focused Lean audit required.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped NumberField
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable (K : Type*) [Field K] [NumberField K]

/-- Exact source scaling, including 1/r: the positive pole of
the classwise ideal zeta at t=1 is transported to the
Faltings fixed-class degree variable s with t=r*s. -/
theorem idealClassZeta_arithmetic_degree_positive_residue
    (C : ClassGroup (𝓞 K)) (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun s : ℝ =>
        (((s-1/r : ℝ) : ℂ) *
          idealClassDirichletZeta K C (((r*s:ℝ):ℂ))))
      (𝓝[>] (1/r))
      (𝓝 ((idealClassResidue K : ℂ)/(r:ℂ))) ∧
    0 < idealClassResidue K/r := by
  have hMap : Tendsto (fun s : ℝ => r*s)
      (𝓝[>] (1/r)) (𝓝[>] (1:ℝ)) := by
    have hAt : r*(1/r) = 1 := by
      field_simp [ne_of_gt hr]
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc :=
        (tendsto_id : Tendsto (fun s : ℝ => s)
          (𝓝 (1/r)) (𝓝 (1/r))).const_mul r
      simpa only [hAt] using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hm := mul_lt_mul_of_pos_left hs hr
      simpa only [hAt] using hm
  have hPole :=
    (idealClassDirichletZeta_positive_residue K C).1
  have hComposed := hPole.comp hMap
  have hDiv : Tendsto (fun s : ℝ =>
      (((r*s-1:ℝ):ℂ) *
        idealClassDirichletZeta K C (((r*s:ℝ):ℂ)))/(r:ℂ))
      (𝓝[>] (1/r))
      (𝓝 ((idealClassResidue K:ℂ)/(r:ℂ))) := by
    simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one] using
      hComposed.div_const (r:ℂ)
  have hIdentity (s : ℝ) :
      (((s-1/r:ℝ):ℂ) *
        idealClassDirichletZeta K C (((r*s:ℝ):ℂ))) =
      ((((r*s-1:ℝ):ℂ) *
        idealClassDirichletZeta K C (((r*s:ℝ):ℂ)))/(r:ℂ)) := by
    push_cast
    field_simp [ne_of_gt hr]
  exact ⟨by simpa only [hIdentity] using hDiv,
    div_pos (idealClassResidue_pos K) hr⟩

end ArithCoh.Faltings.Calculus
