module
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymPair

abbrev Label := Finset (Fin 8)
def twoLabels : Finset Label := Finset.univ.powersetCard 2
/-- The part containing zero is the unique representative of a 4+4 partition. -/
def fourLabels : Finset Label := (Finset.univ.powersetCard 4).filter (fun J => 0 ∈ J)
def goodLabels : Finset (Label × Label) :=
  (twoLabels.product fourLabels).filter (fun z => (z.1 ∩ z.2).card=1)

theorem two_label_count : twoLabels.card=28 := by decide
theorem four_label_count : fourLabels.card=35 := by decide
theorem nonzero_label_count : twoLabels.card+fourLabels.card=63 := by decide
/-- Exhaustive finite proof of the full label count, checked by Lean's
kernel. No sample configurations or native computation are used. -/
theorem good_pair_count : goodLabels.card=560 := by decide

theorem partitions_per_two : ∀ I ∈ twoLabels,
    (fourLabels.filter (fun J => (I ∩ J).card=1)).card=20 := by decide

theorem complement_preserves_separation : ∀ I ∈ twoLabels, ∀ J ∈ fourLabels,
    (I ∩ J).card=1 ↔ (I ∩ Jᶜ).card=1 := by decide

theorem partition_representatives : ∀ J ∈ Finset.univ.powersetCard 4,
    (J ∈ fourLabels ∧ Jᶜ ∉ fourLabels) ∨ (J ∉ fourLabels ∧ Jᶜ ∈ fourLabels) := by decide

abbrev TaggedLabel := Label ⊕ Label
def unorderedPair (z : Label × Label) : Finset TaggedLabel := {Sum.inl z.1,Sum.inr z.2}
def goodUnorderedPairs : Finset (Finset TaggedLabel) := goodLabels.image unorderedPair

theorem unordered_encoding_injective : Function.Injective unorderedPair := by
  intro p q he
  have h1 : Sum.inl p.1 ∈ unorderedPair q := he ▸ (by simp [unorderedPair])
  have h2 : Sum.inr p.2 ∈ unorderedPair q := he ▸ (by simp [unorderedPair])
  simp only [unorderedPair,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,
    Sum.inr.injEq,reduceCtorEq,or_false,false_or] at h1 h2
  exact Prod.ext h1 h2

theorem unordered_pair_card (z : Label × Label) : (unorderedPair z).card=2 := by
  simp [unorderedPair]

theorem actual_unordered_good_count : goodUnorderedPairs.card=560 := by
  rw [goodUnorderedPairs,Finset.card_image_of_injective _ unordered_encoding_injective,good_pair_count]

theorem single_packet_dimensions : (2:ℕ)*(2+1)/2=3 ∧ (63:ℕ)*3=189 ∧ 3<6 := by norm_num

theorem genus_dimensions : (2:ℤ)*5-2=2*(2*3-2) ∧ (3:ℤ)-1=2 ∧
    (2:ℤ)-1=1 ∧ (6:ℤ)/2-1=2 ∧ (4:ℤ)/2-1=1 ∧
    (8:ℤ)+1-3=6 ∧ (2:ℤ)+0=2 := by norm_num

/-- Existence of the actual separated points and three other points in
both halves, without assuming the selected rank conclusion. -/
theorem split_label_data {I J : Label} (hI : I.card=2) (hJ : J.card=4)
    (hsep : (I ∩ J).card=1) : ∃ a b : Fin 8,
    a ∈ I ∧ a ∈ J ∧ b ∈ I ∧ b ∉ J ∧ a ≠ b ∧ I={a,b} ∧
    (J.erase a).card=3 ∧ (Jᶜ.erase b).card=3 := by
  have hnon : (I ∩ J).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hnon
  obtain ⟨haI,haJ⟩ := Finset.mem_inter.mp ha
  have hdiff : (I \ J).card=1 := by
    have hh := Finset.card_sdiff_add_card_inter I J
    omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (I \ J).card by omega)
  obtain ⟨hbI,hbJ⟩ := Finset.mem_sdiff.mp hb
  have hab : a ≠ b := by intro he; exact hbJ (he ▸ haJ)
  have heI : I={a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [hab,hI]
  have hcomp : Jᶜ.card=4 := by rw [Finset.card_compl,hJ]; decide
  refine ⟨a,b,haI,haJ,hbI,hbJ,hab,heI,?_,?_⟩
  · rw [Finset.card_erase_of_mem haJ,hJ]
  · rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hbJ),hcomp]
end ArithCoh.Parshin.PrymPair
