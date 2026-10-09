import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Finite-edge deductions from superadditivity and degree-one homogeneity.
Actual Zhang epsilon / Lear specialization is an external geometric producer;
none is installed as an axiom or concealed inside an Input structure. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentySix
variable {E : Type*} [Fintype E] [DecidableEq E]

def nonnegativeCone : Set (E → ℝ) := {x | ∀ e, 0 ≤ x e}

def edgeVector (e : E) (t : ℝ) : E → ℝ := fun f => if f=e then t else 0

theorem edge_decomposition (l : E → ℝ) :
    (∑ e, edgeVector e (l e)) = l := by
  funext f
  simp [edgeVector, Finset.sum_apply]

/-- A finite-sum theorem on the closed cone; induction handles empty supports. -/
theorem cone_superadditive_sum (F : (E → ℝ) → ℝ)
    (hzero : F 0=0)
    (hs : ∀ a b, a ∈ nonnegativeCone → b ∈ nonnegativeCone → F a+F b ≤ F (a+b))
    {I : Type*} (s : Finset I) (v : I → E → ℝ)
    (hv : ∀ i ∈ s, v i ∈ nonnegativeCone) :
    (∑ i ∈ s, F (v i)) ≤ F (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hrest : (∑ j ∈ s, v j) ∈ nonnegativeCone := by
      intro e
      simp only [Finset.sum_apply]
      exact Finset.sum_nonneg (fun j hj => hv j (Finset.mem_insert_of_mem hj) e)
    exact le_trans (add_le_add (le_refl (F (v i))) (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))))
      (hs (v i) (∑ j ∈ s, v j) (hv i (Finset.mem_insert_self i s)) hrest)

/-- The baseline is derived from the actual coordinate-axis values; it is
not supplied as a hypothesis. This works in every finite dimension. -/
theorem cone_edge_baseline (F : (E → ℝ) → ℝ)
    (hzero : F 0=0)
    (hs : ∀ a b, a ∈ nonnegativeCone → b ∈ nonnegativeCone → F a+F b ≤ F (a+b))
    (hh : ∀ t x, 0 ≤ t → x ∈ nonnegativeCone → F (t • x)=t*F x)
    {l : E → ℝ} (hl : l ∈ nonnegativeCone) :
    (∑ e, l e * F (edgeVector e 1)) ≤ F l := by
  have hv : ∀ e, edgeVector e (l e) ∈ nonnegativeCone := by
    intro e f
    simp only [edgeVector]
    split_ifs <;> first | exact hl e | exact le_refl _
  have h := cone_superadditive_sum F hzero hs Finset.univ (fun e => edgeVector e (l e)) (fun e _ => hv e)
  rw [edge_decomposition] at h
  have he (e : E) : F (edgeVector e (l e)) = l e * F (edgeVector e 1) := by
    have hi : edgeVector e (l e) = l e • edgeVector e 1 := by
      funext f; simp [edgeVector]
    rw [hi]
    exact hh (l e) (edgeVector e 1) (hl e) (by intro f; simp [edgeVector]; split_ifs <;> norm_num)
  simpa only [he] using h

def genusThreeBaseline (bridge : E → Prop) [DecidablePred bridge] (l : E → ℝ) : ℝ :=
  ∑ e, (if bridge e then (5/3:ℝ) else 2/9) * l e

theorem genus_three_edge_bound (F : (E → ℝ) → ℝ) (bridge : E → Prop) [DecidablePred bridge]
    (hzero : F 0=0)
    (hs : ∀ a b, a ∈ nonnegativeCone → b ∈ nonnegativeCone → F a+F b ≤ F (a+b))
    (hh : ∀ t x, 0 ≤ t → x ∈ nonnegativeCone → F (t • x)=t*F x)
    (hAxis : ∀ e, F (edgeVector e 1)=if bridge e then (5/3:ℝ) else 2/9)
    {l : E → ℝ} (hl : l ∈ nonnegativeCone) : genusThreeBaseline bridge l ≤ F l := by
  have h := cone_edge_baseline F hzero hs hh hl
  simpa only [hAxis,genusThreeBaseline,mul_comm] using h

/-- Homogeneity alone forces zero jump on proportional rays. -/
theorem homogeneous_ray_jump_zero (F : (E → ℝ) → ℝ)
    (hh : ∀ t x, 0 ≤ t → x ∈ nonnegativeCone → F (t • x)=t*F x)
    {l : E → ℝ} (hl : l ∈ nonnegativeCone) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F (a • l+b • l)-F (a • l)-F (b • l)=0 := by
  rw [← add_smul,hh (a+b) l (add_nonneg ha hb) hl,hh a l ha hl,hh b l hb hl]
  ring

/-- No positive saving proportional to boundary mass holds for every pair. -/
theorem no_uniform_strict_jump (F : (E → ℝ) → ℝ)
    (hh : ∀ t x, 0 ≤ t → x ∈ nonnegativeCone → F (t • x)=t*F x)
    {l : E → ℝ} (hl : l ∈ nonnegativeCone) (hmass : 0 < ∑ e, l e)
    {c : ℝ} (hc : 0<c) :
    ¬ (∀ a b, a ∈ nonnegativeCone → b ∈ nonnegativeCone →
      c*(∑ e, (a e+b e)) ≤ F (a+b)-F a-F b) := by
  intro h
  have hz := homogeneous_ray_jump_zero F hh hl (a:=1) (b:=1) (by norm_num) (by norm_num)
  simp only [one_smul] at hz
  have hb := h l l hl hl
  rw [hz] at hb
  have hsum : (∑ e, (l e+l e))=2*∑ e, l e := by simp [Finset.sum_add_distrib]; ring
  rw [hsum] at hb
  nlinarith

end ArithCoh.Parshin.IterationTwentySix
