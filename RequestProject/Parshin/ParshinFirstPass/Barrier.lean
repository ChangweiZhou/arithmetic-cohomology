import Mathlib.Tactic

/-! Cost-model barrier and exact coefficient threshold. This does not
construct stable curves realizing arbitrary prescribed thickness. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.ParshinFirstPass

theorem unbounded_local_thickness (c : ℝ) :
    ∃ m : ℕ,c<3*(m : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max c 0)
  have h0 : 0≤(m : ℝ) := Nat.cast_nonneg _
  have hc : c<(m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  refine ⟨m,?_⟩;linarith

/-- If unramified one-node places of every thickness are realized, no fixed
local reduced-node/discriminant coefficient dominates their thick cost. -/
theorem no_uniform_local_bound :
    ¬∃ c₁ c₂ : ℝ,∀ m : ℕ,3*(m : ℝ)≤c₁*1+c₂*0 := by
  rintro ⟨c₁,c₂,h⟩
  obtain ⟨m,hm⟩ := unbounded_local_thickness c₁
  have := h m
  norm_num at this
  linarith

theorem node_threshold (g m c₁ c₂ : ℝ) (hg : 2≤g)
    (hm : m≤3*g-3) (hc : 0≤c₁) (hcoeff : (3/2)*c₁≤c₂) :
    c₁*m≤(2*g-2)*c₂ := by
  have h1 := mul_le_mul_of_nonneg_left hm hc
  have h2 := mul_le_mul_of_nonneg_left hcoeff (by linarith : 0≤2*g-2)
  nlinarith

/-- Under tame additional ramification, the node loss is compensated by
field-discriminant gain exactly when the coefficient budget is nonnegative. -/
theorem tame_cost_monotone (r d r' d' m c₁ c₂ genusFactor : ℝ)
    (hcomp : r+m*d=r'+m*d') (hd : d≤d')
    (hbudget : c₁*m≤genusFactor*c₂) :
    c₁*r+genusFactor*c₂*d≤c₁*r'+genusFactor*c₂*d' := by
  have hnonneg := mul_nonneg (sub_nonneg.mpr hbudget) (sub_nonneg.mpr hd)
  nlinarith [congrArg (fun x : ℝ => c₁*x) hcomp]

lemma candidate_degree_arithmetic : 24*2*3^6*3*8=839808 := by norm_num
lemma petri_rank_difference (g : ℝ) :
    g*(g+1)/2-(3*g-3)=(g-2)*(g-3)/2 := by ring
end ArithCoh.Parshin.ParshinFirstPass
