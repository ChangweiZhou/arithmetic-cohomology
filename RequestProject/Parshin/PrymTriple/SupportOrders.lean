module
public import RequestProject.Parshin.PrymTriple.GoodPairs
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed PrymDesign IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem edge_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (h : Separated b C) (e : Label) (he : e.card=2) :
    addVal R (edgeDifference (branches r b C) e)=if e⊆C then 2*addVal R r else 0 := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
  have hu : IsUnit (orientation (R:=R) i j) := by unfold orientation; split_ifs <;> simp
  have hv := congrArg (addVal R) (oriented_difference (branches r b C) i j hij)
  simp only [addVal_mul,addVal_eq_zero_iff.mpr hu,zero_add] at hv
  rw [←hv,branch_difference_order r hr b C h i j hij]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem good_raw_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (h : Separated b C) (z : Label × Label) (hz : z∈goodLabels) :
    addVal R ((fullPacket (branches r b C)).submatrix id (goodSelection z hz)).det=
      (2*internalEdges C z)*addVal R r := by
  rw [good_raw_matrix,frame_determinant,addVal_mul,
    addVal_eq_zero_iff.mpr (frameSign_isUnit _),zero_add,labelFrame_support,
    valuation_product]
  have he (e : Label) (he : e∈pairSupport z.1 z.2) :
      addVal R (edgeDifference (branches r b C) e)=if e⊆C then 2*addVal R r else 0 :=
    edge_order r hr b C h e (Finset.mem_powersetCard.mp (support_subset z hz he)).2
  calc
    _=∑ e∈pairSupport z.1 z.2, if e⊆C then 2*addVal R r else 0 :=
      Finset.sum_congr rfl he
    _=_ := by
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const]
      simp [internalEdges,nsmul_eq_mul,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm]

end ArithCoh.Parshin.PrymTriple
