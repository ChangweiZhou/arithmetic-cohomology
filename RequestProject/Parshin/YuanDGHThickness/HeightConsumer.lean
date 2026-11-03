module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

/-- The missing tuple producer must control its Neron--Tate cost by thickness,
with the quantitative coefficient condition. The lower wall absorbs strict slack. -/
theorem dgh_thickness_consumer (h T H c1 c2 a b L : ℝ)
    (hc1 : 0 < c1) (hlower : c1*h-c2 ≤ H)
    (hproducer : H ≤ a*T+b) (hratio : 3*a ≤ c1) (hwall : L ≤ T) :
    3*h-T ≤ (3*(b+c2)+(3*a-c1)*L)/c1 := by
  apply (le_div_iff₀ hc1).2
  have hslack : (3*a-c1)*T ≤ (3*a-c1)*L :=
    mul_le_mul_of_nonpos_left hwall (by linarith)
  nlinarith

/-- Point production is explicitly quantified for every permitted curve; membership
in the lower-bound locus is essential and cannot be dropped by taking equal points. -/
theorem dgh_with_tuple_producer {C P : Type*}
    (allowed : C → Prop) (good : C → P → Prop)
    (h T : C → ℝ) (H : C → P → ℝ) (c1 c2 a b L : ℝ)
    (hc1 : 0 < c1) (hratio : 3*a ≤ c1)
    (hlower : ∀ c p, good c p → c1*h c-c2 ≤ H c p)
    (hproducer : ∀ c, allowed c → ∃ p, good c p ∧ H c p ≤ a*T c+b)
    (hwall : ∀ c, allowed c → L ≤ T c) :
    ∀ c, allowed c → 3*h c-T c ≤ (3*(b+c2)+(3*a-c1)*L)/c1 := by
  intro c hc
  obtain ⟨p, hp, hb⟩ := hproducer c hc
  exact dgh_thickness_consumer _ _ _ _ _ _ _ _ hc1 (hlower c p hp) hb hratio (hwall c hc)

theorem comparison_alone_insufficient :
    ¬ ∀ h Wa E : ℝ, h/12 ≤ Wa → Wa ≤ Wa+E → Wa+E ≤ 12*h → Wa+E ≤ 9*h := by
  intro h
  have := h 1 12 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

theorem quotient_total_cost (he h cost k : ℝ)
    (hiso : |he-h| ≤ k/2) (hcost : cost = 12*he) :
    |cost-12*h| ≤ 6*k := by
  have hi := abs_le.mp hiso
  apply abs_le.mpr
  constructor <;> linarith

theorem quotient_switch_cost (cost1 cost2 h k : ℝ)
    (h1 : |cost1-12*h| ≤ 6*k) (h2 : |cost2-12*h| ≤ 6*k) :
    |cost1-cost2| ≤ 12*k := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  apply abs_le.mpr
  constructor <;> linarith

end ArithCoh.Parshin.YuanDGHThickness
