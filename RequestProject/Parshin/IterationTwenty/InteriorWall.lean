import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A portable conditional obstruction: bounded analytic terms cannot cancel
an interior modular zero. No smooth-family continuity/divisor theorem is assumed
as an axiom; boundedness and order-of-zero estimates are named inputs. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace ArithCoh.Parshin.IterationTwenty

theorem interior_error_bound {B M L Phi Cb Cm : ℝ}
    (hPhi : Phi=B-2*M/3) (hB : |B|≤Cb) (hM : |M+2*L|≤Cm) :
    |Phi-4*L/3|≤Cb+2*Cm/3 := by
  obtain ⟨hb1,hb2⟩ := abs_le.mp hB
  obtain ⟨hm1,hm2⟩ := abs_le.mp hM
  apply abs_le.mpr
  constructor <;> linarith

/-- If L=-log|s| tends to infinity, a double modular zero forces Phi to
infinity even if all the remaining analytic terms are bounded. -/
theorem interior_wall {X : Type*} {l : Filter X} {B M L Phi : X→ℝ} {Cb Cm : ℝ}
    (hL : Tendsto L l atTop) (hPhi : ∀ x, Phi x=B x-2*M x/3)
    (hB : ∀ x, |B x|≤Cb) (hM : ∀ x, |M x+2*L x|≤Cm) :
    Tendsto Phi l atTop := by
  have hg := hL.const_mul_atTop (by norm_num : (0:ℝ)<4/3)
  have h := tendsto_atTop_add_const_right l (-(Cb+2*Cm/3)) hg
  apply tendsto_atTop_mono (fun x => ?_) h
  have hh := (abs_le.mp (interior_error_bound (hPhi x) (hB x) (hM x))).1
  linarith

/-- A scalar countermodel: zero energies and zero boundary do not bound the
archimedean cost. This is not a family of arithmetic curves. -/
theorem zero_energy_unbounded (C : ℝ) :
    ∃ L M Phi : ℝ, 0≤L ∧ M= -2*L ∧ Phi= -(2/3)*M ∧ C<Phi := by
  refine ⟨|C|+1,-2*(|C|+1),(4/3)*(|C|+1),?_,rfl,?_,?_⟩
  · positivity
  · ring
  · have := le_abs_self C
    have := abs_nonneg C
    linarith

end ArithCoh.Parshin.IterationTwenty
