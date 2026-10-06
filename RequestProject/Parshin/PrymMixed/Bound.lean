module
public import RequestProject.Parshin.PrymMixed.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMixed
open PrymBoundary IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

theorem eval_generator_mem (a : Fin 8 → R) (x : R) (i j : Fin 8) (hij : i ≠ j) :
    (x-a i)*(x-a j) ∈ evaluationIdeal a x := by
  by_cases hlt : i<j
  · exact Ideal.subset_span (Set.mem_range.mpr ⟨⟨(i,j),hlt⟩,rfl⟩)
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
    rw [mul_comm]
    exact Ideal.subset_span (Set.mem_range.mpr ⟨⟨(j,i),hgt⟩,rfl⟩)

theorem anchor_difference_mem (a : Fin 8 → R) (r s i : Fin 8)
    (hab : IsUnit (a s-a r)) (his : i ≠ s) : a r-a i ∈ evaluationIdeal a (a r) := by
  have hu : IsUnit (a r-a s) := by convert hab.neg using 1 <;> ring
  obtain ⟨U,hU⟩ := hu
  have hm := eval_generator_mem a (a r) i s his
  have hh := (evaluationIdeal a (a r)).mul_mem_left (↑U⁻¹ : R) hm
  rw [←hU] at hh
  have he : (↑U⁻¹ : R)*((a r-a i)*↑U)=a r-a i := by
    calc _=((↑U⁻¹:R)*↑U)*(a r-a i) := by ring
         _=a r-a i := by simp
  rwa [he] at hh

theorem cluster_difference_mem (a : Fin 8 → R) (r s i j : Fin 8)
    (hab : IsUnit (a s-a r)) (his : i ≠ s) (hjs : j ≠ s) :
    a i-a j ∈ evaluationIdeal a (a r) := by
  have hh := (evaluationIdeal a (a r)).sub_mem
    (anchor_difference_mem a r s j hab hjs) (anchor_difference_mem a r s i hab his)
  convert hh using 1 <;> ring

/-- Either evaluation ideal is already the unit ideal. -/
theorem evaluation_ideal_alternative [IsLocalRing R] (a : Fin 8 → R) (r s : Fin 8)
    (hab : IsUnit (a s-a r)) : evaluationIdeal a (a r)=⊤ ∨ evaluationIdeal a (a s)=⊤ := by
  classical
  by_cases ht : evaluationIdeal a (a r)=⊤
  · exact Or.inl ht
  · right
    have hex : ∀ r s : Fin 8, ∃ k : Fin 8, k ≠ r ∧ k ≠ s := by decide
    obtain ⟨k,hkr,hks⟩ := hex r s
    have hm := anchor_difference_mem a r s k hab hks
    have hn : ¬IsUnit (a r-a k) := by
      intro hu
      exact ht (Ideal.eq_top_of_isUnit_mem _ hm hu)
    have hz : IsLocalRing.residue R (a r-a k)=0 :=
      not_ne_iff.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
    have he : IsLocalRing.residue R (a r)=IsLocalRing.residue R (a k) := by
      apply sub_eq_zero.mp; simpa only [map_sub] using hz
    have hs : IsUnit (a s-a k) := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      have hh := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hab
      simpa only [map_sub,he] using hh
    have hub : IsUnit (a r-a s) := by convert hab.neg using 1 <;> ring
    exact Ideal.eq_top_of_isUnit_mem _ (anchor_difference_mem a s r k hub hkr) hs

def branchDiscriminant (a : Fin 8 → R) : R :=
  ∏ z : PairIndex, (a z.val.1-a z.val.2)^2

def clusterPairs (s : Fin 8) : Finset PairIndex :=
  Finset.univ.filter (fun z => z.val.1 ≠ s ∧ z.val.2 ≠ s)

theorem cluster_pair_count : ∀ s : Fin 8, (clusterPairs s).card=21 := by decide

variable [IsDomain R] [IsDiscreteValuationRing R]

def idealOrder (I : Ideal R) : ℕ∞ := addVal R (Submodule.IsPrincipal.generator I)

theorem discriminant_order (a : Fin 8 → R) :
    addVal R (branchDiscriminant a)=2*∑ z : PairIndex, addVal R (a z.val.1-a z.val.2) := by
  rw [branchDiscriminant,PrymDesign.valuation_product]
  simp only [addVal_pow,nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  norm_cast

theorem cluster_order_bound (a : Fin 8 → R) (r s : Fin 8)
    (hab : IsUnit (a s-a r)) :
    42*idealOrder (evaluationIdeal a (a r)) ≤ addVal R (branchDiscriminant a) := by
  have hle (z : PairIndex) (hz : z ∈ clusterPairs s) :
      idealOrder (evaluationIdeal a (a r)) ≤ addVal R (a z.val.1-a z.val.2) := by
    apply addVal_le_iff_dvd.mpr
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hz
    exact cluster_difference_mem a r s _ _ hab h1 h2
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_const,cluster_pair_count,nsmul_eq_mul] at hsum
  have hsub : (∑ z ∈ clusterPairs s, addVal R (a z.val.1-a z.val.2)) ≤
      ∑ z : PairIndex, addVal R (a z.val.1-a z.val.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  rw [discriminant_order]
  have hh := mul_le_mul_left' (hsum.trans hsub) (2 : ℕ∞)
  simpa only [←mul_assoc,show (2 : ℕ∞)*21=42 by norm_num] using hh

/-- The sharper raw bound holds on every unit-separated chart. Infinity
also covers coincident generic coordinates; no finite-rank assumption is used. -/
theorem raw_bound_42 (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) :
    42*idealOrder (Envelope.minorIdeal (fullFinMatrix a)) ≤ addVal R (branchDiscriminant a) := by
  rw [full_minor_ideal_product a r s hrs hab]
  rcases evaluation_ideal_alternative a r s hab with hA | hB
  · rw [hA,Ideal.top_mul]
    have hub : IsUnit (a r-a s) := by convert hab.neg using 1 <;> ring
    exact cluster_order_bound a s r hub
  · rw [hB,Ideal.mul_top]
    exact cluster_order_bound a r s hab
end ArithCoh.Parshin.PrymMixed
