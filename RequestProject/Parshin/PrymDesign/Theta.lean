module
public import RequestProject.Parshin.PrymDesign.Design
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary

/-- The even-subset model's quadratic parity; identifying it with a theta
quadratic refinement is a geometric input, not asserted by this definition. -/
def quadraticParity (I : Label) : ℕ := (I.card / 2) % 2
def polarParity (I J : Label) : ℕ := (I ∩ J).card % 2

theorem complement_quadratic_parity (I : Label) (h : I.card % 2=0) :
    quadraticParity Iᶜ=quadraticParity I := by
  have hc := Finset.card_le_univ I
  rw [quadraticParity,Finset.card_compl,quadraticParity]
  simp only [Fintype.card_fin] at hc ⊢
  omega

/-- The polarization identity in the even-subset model. -/
theorem quadratic_polarization (I J : Label) (hI : I.card % 2=0) (hJ : J.card % 2=0) :
    quadraticParity (symmDiff I J) =
      (quadraticParity I + quadraticParity J + polarParity I J) % 2 := by
  have hd : Disjoint (I \ J) (J \ I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hc := Finset.card_union_of_disjoint hd
  have hi := Finset.card_sdiff_add_card_inter I J
  have hj := Finset.card_sdiff_add_card_inter J I
  rw [Finset.inter_comm J I] at hj
  simp only [quadraticParity, polarParity, symmDiff_def, Finset.sup_eq_union]
  omega

/-- Mixed-type nonorthogonality is exactly the separated-label condition. -/
theorem good_pair_parity (I J : Label) (hI : I ∈ twoLabels) (hJ : J ∈ fourLabels) :
    (I,J) ∈ goodLabels ↔
      quadraticParity I=1 ∧ quadraticParity J=0 ∧ polarParity I J=1 := by
  have hic : I.card=2 := (Finset.mem_powersetCard.mp hI).2
  have hjc : J.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
  have hi : (I ∩ J).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hic
  simp [goodLabels,hI,hJ,quadraticParity,polarParity,hic,hjc]
  omega
end ArithCoh.Parshin.PrymDesign
