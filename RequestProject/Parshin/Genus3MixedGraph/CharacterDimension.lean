import RequestProject.Parshin.Genus3MixedGraph.CharacterBoundary
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Kernel dimensions of the explicit signed-incidence sectors. Unlike the
Euler census, these are finranks of actual cycle coefficient submodules. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

def lineMap (a b : ℝ) : ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun t := (a*t,b*t)
  map_add' := by intro t u; ext <;> simp <;> ring
  map_smul' := by intro r t; ext <;> simp <;> ring

theorem mem_x_line (z : ℝ × ℝ) :
    z ∈ LinearMap.range (lineMap 1 0) ↔ z.2=0 := by
  constructor
  · rintro ⟨t,ht⟩
    have := congrArg Prod.snd ht
    simpa [lineMap] using this.symm
  · intro hz
    refine ⟨z.1,?_⟩
    ext <;> simp [lineMap,hz]

theorem mem_y_line (z : ℝ × ℝ) :
    z ∈ LinearMap.range (lineMap 0 1) ↔ z.1=0 := by
  constructor
  · rintro ⟨t,ht⟩
    have := congrArg Prod.fst ht
    simpa [lineMap] using this.symm
  · intro hz
    refine ⟨z.2,?_⟩
    ext <;> simp [lineMap,hz]

theorem mem_negative_line (z : ℝ × ℝ) :
    z ∈ LinearMap.range (lineMap (-1) 1) ↔ z.1+z.2=0 := by
  constructor
  · rintro ⟨t,ht⟩
    rw [←ht]
    simp [lineMap]
  · intro hz
    refine ⟨z.2,?_⟩
    ext <;> simp [lineMap] <;> linarith

def normalSpace (k : Label) : Submodule ℝ (ℝ × ℝ) :=
  if ¬loopSurvives k then
    if bSurvives k then ⊥ else LinearMap.range (lineMap 1 0)
  else if aSurvives k then
    if sigmaLabel k=1 then
      if bSurvives k then ⊥ else LinearMap.range (lineMap (-1) 1)
    else LinearMap.range (lineMap 0 1)
  else if bSurvives k then LinearMap.range (lineMap 0 1) else ⊤

theorem cycleSpace_eq_normal (k : Label) : cycleSpace k=normalSpace k := by
  have hAL : aSurvives k → loopSurvives k := fun h => h.2
  by_cases hl : loopSurvives k <;> by_cases ha : aSurvives k <;>
    by_cases hb : bSurvives k <;> by_cases hs : sigmaLabel k=1
  all_goals try exact False.elim (hl (hAL ha))
  all_goals
    ext z
    change cycleConditions k z ↔ z∈normalSpace k
    simp only [cycleConditions,normalSpace,hl,ha,hb,hs,not_true_eq_false,not_false_eq_true,
      if_true,if_false,false_implies,true_implies,and_true,true_and,
      add_zero,mem_x_line,mem_y_line,mem_negative_line,
      Submodule.mem_bot,Submodule.mem_top,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  all_goals try rfl
  all_goals first | tauto | (constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith)

/-- Finite rank certificate for the piecewise normal form, separately checked
against the Euler label formula. -/
def normalRank (k : Label) : ℕ :=
  if ¬loopSurvives k then (if bSurvives k then 0 else 1)
  else if aSurvives k then
    (if sigmaLabel k=1 then (if bSurvives k then 0 else 1) else 1)
  else if bSurvives k then 1 else 2

theorem normalRank_eq_sectorRank : ∀ k : Label, normalRank k=sectorRank k := by
  decide +kernel

theorem lineMap_injective {a b : ℝ} (h : a≠0 ∨ b≠0) :
    Function.Injective (lineMap a b) := by
  intro t u he
  rcases h with ha|hb
  · have hf:=congrArg Prod.fst he
    exact (mul_left_cancel₀ ha) (by simpa [lineMap] using hf)
  · have hf:=congrArg Prod.snd he
    exact (mul_left_cancel₀ hb) (by simpa [lineMap] using hf)

theorem line_finrank {a b : ℝ} (h : a≠0 ∨ b≠0) :
    Module.finrank ℝ (LinearMap.range (lineMap a b))=1 := by
  rw [LinearMap.finrank_range_of_inj (lineMap_injective h)]
  simp

theorem cycleSpace_finrank (k : Label) : Module.finrank ℝ (cycleSpace k)=sectorRank k := by
  rw [cycleSpace_eq_normal,←normalRank_eq_sectorRank k]
  have hX : Module.finrank ℝ (LinearMap.range (lineMap 1 0))=1 :=
    line_finrank (Or.inl (by norm_num))
  have hY : Module.finrank ℝ (LinearMap.range (lineMap 0 1))=1 :=
    line_finrank (Or.inr (by norm_num))
  have hD : Module.finrank ℝ (LinearMap.range (lineMap (-1) 1))=1 :=
    line_finrank (Or.inl (by norm_num))
  by_cases hl : loopSurvives k <;> by_cases ha : aSurvives k <;>
    by_cases hb : bSurvives k <;> by_cases hs : sigmaLabel k=1
  all_goals first
    | (have he : normalSpace k=(⊥ : Submodule ℝ (ℝ × ℝ)) := by simp [normalSpace,hl,ha,hb,hs]
       rw [he]
       simp [normalRank,hl,ha,hb,hs,hX,hY,hD])
    | (have he : normalSpace k=LinearMap.range (lineMap 1 0) := by simp [normalSpace,hl,ha,hb,hs]
       rw [he]
       simp [normalRank,hl,ha,hb,hs,hX,hY,hD])
    | (have he : normalSpace k=LinearMap.range (lineMap 0 1) := by simp [normalSpace,hl,ha,hb,hs]
       rw [he]
       simp [normalRank,hl,ha,hb,hs,hX,hY,hD])
    | (have he : normalSpace k=LinearMap.range (lineMap (-1) 1) := by simp [normalSpace,hl,ha,hb,hs]
       rw [he]
       simp [normalRank,hl,ha,hb,hs,hX,hY,hD])
    | (have he : normalSpace k=(⊤ : Submodule ℝ (ℝ × ℝ)) := by simp [normalSpace,hl,ha,hb,hs]
       rw [he]
       simp [normalRank,hl,ha,hb,hs,hX,hY,hD])

theorem actual_nontrivial_sector_rank_sum :
    (∑ k : Label, if k=0 then 0 else Module.finrank ℝ (cycleSpace k))=72 := by
  simp_rw [cycleSpace_finrank]
  exact nontrivial_rank_sum

theorem actual_all_sector_rank_sum :
    (∑ k : Label, Module.finrank ℝ (cycleSpace k))=73 := by
  simp_rw [cycleSpace_finrank]
  exact all_rank_sum

end ArithCoh.Parshin.Genus3MixedGraph
