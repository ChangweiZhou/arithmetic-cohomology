module
public import RequestProject.Parshin.PrymTriple.Stable
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

/-- Primitive branch separation conditions, rather than determinant hypotheses. -/
structure Separated (b : Fin 8 → R) (C : Label) : Prop where
  outside_unit : ∀ i, i∉C → IsUnit (b i)
  inside_difference : ∀ i j, i∈C → j∈C → i≠j → IsUnit (b i-b j)
  outside_difference : ∀ i j, i∉C → j∉C → i≠j → IsUnit (b i-b j)

theorem scaled_sub_unit [IsLocalRing R] (r b c : R) (hr : ¬IsUnit r) (hc : IsUnit c) :
    IsUnit (r^2*b-c) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have hr0 : IsLocalRing.residue R r=0 := by
    by_contra h; exact hr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)
  have hc0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hc
  simpa [map_sub,map_mul,map_pow,hr0] using neg_ne_zero.mpr hc0

theorem outside_scaled_sub_unit [IsLocalRing R] (r b c : R) (hr : ¬IsUnit r) (hc : IsUnit c) :
    IsUnit (c-r^2*b) := by
  rw [show c-r^2*b=-(r^2*b-c) by ring]
  exact (scaled_sub_unit r b c hr hc).neg

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem branch_difference_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (h : Separated b C) (i j : Fin 8) (hij : i≠j) :
    addVal R (branches r b C i-branches r b C j)=
      if i∈C ∧ j∈C then 2*addVal R r else 0 := by
  by_cases hi : i∈C <;> by_cases hj : j∈C
  · have he : branches r b C i-branches r b C j=r^2*(b i-b j) := by
      simp [branches,hi,hj]; ring
    rw [he,addVal_mul,addVal_pow,addVal_eq_zero_iff.mpr (h.inside_difference i j hi hj hij)]
    simp [hi,hj]
  · simp [branches,hi,hj,addVal_eq_zero_iff.mpr
      (scaled_sub_unit r (b i) (b j) hr (h.outside_unit j hj))]
  · simp [branches,hi,hj,addVal_eq_zero_iff.mpr
      (outside_scaled_sub_unit r (b j) (b i) hr (h.outside_unit i hi))]
  · simp [branches,hi,hj,addVal_eq_zero_iff.mpr (h.outside_difference i j hi hj hij)]

theorem internal_ordered_count : ∀ C∈triples,
    (∑ i : Fin 8, ∑ j : Fin 8, if i≠j ∧ i∈C ∧ j∈C then 1 else 0 : ℕ)=6 := by
  intro C hC
  have hc : C.card=3 := (Finset.mem_powersetCard.mp hC).2
  have he (i : Fin 8) :
      (∑ j : Fin 8, if i≠j ∧ i∈C ∧ j∈C then 1 else 0 : ℕ)=if i∈C then 2 else 0 := by
    by_cases hi : i∈C
    · rw [Finset.sum_boole]
      have hf : Finset.univ.filter (fun j : Fin 8 => i≠j ∧ i∈C ∧ j∈C)=C.erase i := by
        ext j; simp [hi,ne_comm,and_comm]
      rw [hf,Finset.card_erase_of_mem hi,hc]; simp [hi]
    · simp [hi]
  simp_rw [he]
  have hh : (∑ i : Fin 8, if i∈C then 2 else 0 : ℕ)=C.card*2 := by
    rw [←Finset.sum_filter]
    simp
  rw [hh,hc]

theorem branch_discriminant_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (C : Label) (hC : C∈triples) (h : Separated b C) :
    addVal R (PrymUniversal.branchDiscriminant (branches r b C))=12*addVal R r := by
  rw [PrymUniversal.discriminant_order]
  have he (i j : Fin 8) :
      (if i≠j then addVal R (branches r b C i-branches r b C j) else 0)=
      ((if i≠j ∧ i∈C ∧ j∈C then 1 else 0 : ℕ):ℕ∞)*(2*addVal R r) := by
    by_cases hij : i≠j
    · rw [if_pos hij,branch_difference_order r hr b C h i j hij]
      split_ifs <;> simp_all
    · simp [hij]
  simp_rw [he]
  simp_rw [←Finset.sum_mul]
  simp_rw [←Nat.cast_sum]
  rw [internal_ordered_count C hC]
  norm_num [←mul_assoc]

def stableFinMatrix (r : R) (b : Fin 8 → R) (C : Label) : Matrix (Fin 6) (Fin 189) R :=
  (stablePacket r b C).submatrix id columnEquiv.symm

theorem weighted_minimum (r : R) (b : Fin 8 → R) (C : Label) (hC : C∈triples) :
    ∃ s : Fin 6 → Fin 189,
      2*addVal R r+idealOrder (Envelope.minorIdeal (stableFinMatrix r b C))=
        addVal R ((fullFinMatrix (branches r b C)).submatrix id s).det+
          (∑ j,weight C (columnEquiv.symm (s j)))*addVal R r ∧
      ∀ u : Fin 6 → Fin 189,
        addVal R ((fullFinMatrix (branches r b C)).submatrix id s).det+
          (∑ j,weight C (columnEquiv.symm (s j)))*addVal R r ≤
        addVal R ((fullFinMatrix (branches r b C)).submatrix id u).det+
          (∑ j,weight C (columnEquiv.symm (u j)))*addVal R r := by
  have hf : targetFrame r*stableFinMatrix r b C=
      fullFinMatrix (branches r b C)*Matrix.diagonal
        (fun j => r^(weight C (columnEquiv.symm j))) := by
    ext i j
    have h := congrArg (fun A : Matrix (Fin 6) PacketIndex R => A i (columnEquiv.symm j))
      (integral_frame_identity r b C hC)
    simp only [Matrix.mul_diagonal] at h ⊢
    simpa only [stableFinMatrix,fullFinMatrix,Matrix.mul_apply,Matrix.submatrix_apply] using h
  obtain ⟨s,hs,hm⟩ := PrymUniversal.weighted_packet_minimum (targetFrame r)
    (fullFinMatrix (branches r b C)) (stableFinMatrix r b C) _ hf
  refine ⟨s,?_,?_⟩
  · simpa [target_determinant,addVal_pow,nsmul_eq_mul,←Finset.sum_mul,←Nat.cast_sum] using hs
  · intro u
    simpa [addVal_pow,nsmul_eq_mul,←Finset.sum_mul,←Nat.cast_sum] using hm u
end ArithCoh.Parshin.PrymTriple
