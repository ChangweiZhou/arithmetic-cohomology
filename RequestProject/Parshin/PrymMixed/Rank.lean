module
public import RequestProject.Parshin.PrymMixed.Bound
public import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary
variable {K : Type*} [Field K]

def AllSame (a : Fin 8 → K) : Prop := ∀ i, a i=a 0
def SevenOne (a : Fin 8 → K) : Prop :=
  ∃ r s : Fin 8, r ≠ s ∧ a s ≠ a r ∧ ∀ i, i ≠ s → a i=a r

def qBasis (x : K) : Matrix (Fin 6) (Fin 4) K :=
  !![x*x,0,0,0;-(x+x),x*x,0,0;1,-(x+x),x*x,0;
     0,1,-(x+x),0;0,0,1,0;0,0,0,1]

theorem qBasis_injective (x : K) : Function.Injective (qBasis x).mulVecLin := by
  intro p q hp
  have h2 := congrFun hp 4
  have h1 := congrFun hp 3
  have h0 := congrFun hp 2
  have h3 := congrFun hp 5
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,qBasis] at h2 h1 h0 h3
  ext j
  fin_cases j
  · change p 0=q 0
    linear_combination h0+(x+x)*h1+((x+x)^2-x*x)*h2
  · change p 1=q 1
    linear_combination h1+(x+x)*h2
  · exact h2
  · exact h3

theorem qBasis_qColumn (x : K) (k : Fin 3) : (qBasis x).col k.castSucc=qColumn x x k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [qBasis,qColumn,Matrix.col]

theorem qBasis_odd (x : K) : (qBasis x).col 3=oddColumn := by
  ext i; fin_cases i <;> simp [qBasis,oddColumn,Matrix.col]

theorem all_same_image (a : Fin 8 → K) (h : AllSame a) :
    rawImage a=LinearMap.range (qBasis (a 0)).mulVecLin := by
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v (⟨z,rfl⟩ | hv)
    · rcases z with ⟨ij,k⟩
      change qColumn (a ij.val.1) (a ij.val.2) k ∈ _
      rw [h ij.val.1,h ij.val.2,←qBasis_qColumn]
      exact Submodule.subset_span (Set.mem_range.mpr ⟨_,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp hv
      exact Submodule.subset_span (Set.mem_range.mpr ⟨3,qBasis_odd _⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    by_cases hj : j=3
    · subst j; rw [qBasis_odd]; exact odd_mem a
    · have hlt : j.val < 3 := by omega
      let k : Fin 3 := ⟨j.val,hlt⟩
      have he : k.castSucc=j := Fin.ext rfl
      rw [←he,qBasis_qColumn]
      have hh := q_mem a 0 1 (by decide) k
      rwa [h 1] at hh

theorem all_same_rank (a : Fin 8 → K) (h : AllSame a) : (fullPacket a).rank=4 := by
  rw [Matrix.rank,full_image_compression,all_same_image a h,LinearMap.finrank_range_of_inj (qBasis_injective (a 0))]
  simp

theorem seven_first_ideal (a : Fin 8 → K) (r s : Fin 8) (hrs : r ≠ s)
    (hc : ∀ i, i ≠ s → a i=a r) : evaluationIdeal a (a r)=⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨z,rfl⟩
  change (a r-a z.val.1)*(a r-a z.val.2)=0
  by_cases hi : z.val.1=s
  · have hj : z.val.2 ≠ s := by intro he; have ht := z.property; rw [hi,he] at ht; exact lt_irrefl _ ht
    rw [hc _ hj,sub_self,mul_zero]
  · rw [hc _ hi,sub_self,zero_mul]

theorem seven_second_ideal (a : Fin 8 → K) (r s : Fin 8) (hs : a s ≠ a r)
    (hc : ∀ i, i ≠ s → a i=a r) : evaluationIdeal a (a s)=⊤ := by
  have hex : ∀ r s : Fin 8, ∃ k : Fin 8, k ≠ r ∧ k ≠ s := by decide
  obtain ⟨k,hkr,hks⟩ := hex r s
  have hm := eval_generator_mem a (a s) r k hkr.symm
  rw [hc k hks] at hm
  exact Ideal.eq_top_of_isUnit_mem _ hm (isUnit_iff_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr hs)))

theorem seven_one_rank (a : Fin 8 → K) (h : SevenOne a) : (fullPacket a).rank=5 := by
  obtain ⟨r,s,hrs,hs,hc⟩ := h
  have hab : IsUnit (a s-a r) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hs)
  have he : rawImage a=LinearMap.ker (evalLinear (a r)) := by
    ext v
    rw [raw_image_iff a r s hrs hab,seven_first_ideal a r s hrs hc,seven_second_ideal a r s hs hc]
    simp [LinearMap.mem_ker,evalLinear]
  rw [Matrix.rank,full_image_compression,he]
  have surj : Function.Surjective (evalLinear (a r)) := by
    intro z; exact ⟨![z,0,0,0,0,0],by simp [evalLinear,evaluate]⟩
  have hh := (evalLinear (a r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at hh
  have h6 : Module.finrank K (Six K)=6 := by simp [Six]
  have h1 : Module.finrank K K=1 := Module.finrank_self K
  have hn : 1+Module.finrank K (LinearMap.ker (evalLinear (a r)))=6 := by simpa only [h6,h1] using hh
  exact Nat.add_left_cancel (hn.trans (by decide : (6:ℕ)=1+5))

theorem other_rank (a : Fin 8 → K) (hSame : ¬AllSame a) (hSeven : ¬SevenOne a) : (fullPacket a).rank=6 := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : Fin 8, a s ≠ a 0 := by simpa [AllSame] using hSame
  have hrs : (0 : Fin 8) ≠ s := by intro he; exact hs (congrArg a he.symm)
  have hab : IsUnit (a s-a 0) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hs)
  have htop (r t : Fin 8) (hrt : r ≠ t) (hat : IsUnit (a t-a r)) : evaluationIdeal a (a r)=⊤ := by
    rcases (evaluationIdeal a (a r)).eq_bot_or_top with hb | ht
    · exfalso
      apply hSeven
      have hne : a t ≠ a r := sub_ne_zero.mp (isUnit_iff_ne_zero.mp hat)
      refine ⟨r,t,hrt,hne,?_⟩
      intro i hit
      have hm := anchor_difference_mem a r t i hat hit
      rw [hb,Ideal.mem_bot] at hm
      exact (sub_eq_zero.mp hm).symm
    · exact ht
  have ha := htop 0 s hrs hab
  have hub : IsUnit (a 0-a s) := by convert hab.neg using 1 <;> ring
  have hb := htop s 0 hrs.symm hub
  have he : rawImage a=⊤ := by
    ext v
    rw [raw_image_iff a 0 s hrs hab,ha,hb]
    simp
  rw [Matrix.rank,full_image_compression,he,finrank_top]
  simp [Six]
end ArithCoh.Parshin.PrymMixed
