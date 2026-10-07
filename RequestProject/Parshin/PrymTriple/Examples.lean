module
public import RequestProject.Parshin.PrymTriple.Regime
public import RequestProject.Parshin.PrymTriple.BlockCokernel
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

def firstSelection : Fin 6 → PacketIndex :=
  ![.inl (⟨(0,1),by decide⟩,0),.inl (⟨(0,1),by decide⟩,1),
    .inl (⟨(0,1),by decide⟩,2),.inr (⟨{0,2,3,4},by decide⟩,0),
    .inr (⟨{0,2,3,4},by decide⟩,1),.inr (⟨{0,2,3,4},by decide⟩,2)]

def repairSelection : Fin 6 → PacketIndex :=
  ![.inl (⟨(2,5),by decide⟩,0),.inl (⟨(2,5),by decide⟩,1),
    .inl (⟨(2,5),by decide⟩,2),.inr (⟨{0,5,6,7},by decide⟩,1),
    .inr (⟨{0,5,6,7},by decide⟩,0),.inr (⟨{0,5,6,7},by decide⟩,2)]

def thirdLabels : Fin 8 → Fin 8 := ![3,4,0,1,5,2,6,7]
def thirdSelection : Fin 6 → PacketIndex :=
  ![.inl (⟨(3,4),by decide⟩,0),.inl (⟨(3,4),by decide⟩,1),
    .inl (⟨(3,4),by decide⟩,2),.inr (⟨{0,1,3,5},by decide⟩,0),
    .inr (⟨{0,1,3,5},by decide⟩,1),.inr (⟨{0,1,3,5},by decide⟩,2)]

/-- The selected matrices are submatrices of the same 189-column integral packet. -/
def firstStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  (stablePacket r b originalCluster).submatrix id firstSelection
def repairStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  (stablePacket r b originalCluster).submatrix id repairSelection
def thirdStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  (stablePacket r b originalCluster).submatrix id thirdSelection

theorem orderedQuartic_enumeration (a : Fin 8 → R) (S : Label) (hS : S.card=4)
    (l : Fin 4 → Fin 8) (hm : ∀ i, l i∈S) (hl : StrictMono l) :
    orderedQuartic a S hS=quartic (a (l 0)) (rootsCubic (a (l 1)) (a (l 2)) (a (l 3))) := by
  have he := Finset.orderEmbOfFin_unique hS hm hl
  change quartic (a ((S.orderEmbOfFin hS) 0)) (rootsCubic
    (a ((S.orderEmbOfFin hS) 1)) (a ((S.orderEmbOfFin hS) 2)) (a ((S.orderEmbOfFin hS) 3)))=_
  rw [←he]

theorem first_raw (a : Fin 8 → R) :
    (fullPacket a).submatrix id firstSelection=branchMatrix a := by
  have hm : (fullPacket a).submatrix id firstSelection=jointMatrix (a 0) (a 1)
      (orderedQuartic a {0,2,3,4} (by decide))
      (orderedQuartic a ({0,2,3,4}:Label)ᶜ (by decide)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm,orderedQuartic_enumeration a _ _ (![0,2,3,4]) (by decide) (by decide),
    orderedQuartic_enumeration a _ _ (![1,5,6,7]) (by decide) (by decide)]
  rfl

theorem repair_raw (a : Fin 8 → R) :
    (fullPacket a).submatrix id repairSelection=repairMatrix a := by
  have hm : (fullPacket a).submatrix id repairSelection=jointMatrix (a 2) (a 5)
      (orderedQuartic a ({0,5,6,7}:Label)ᶜ (by decide))
      (orderedQuartic a {0,5,6,7} (by decide)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm,orderedQuartic_enumeration a _ _ (![1,2,3,4]) (by decide) (by decide),
    orderedQuartic_enumeration a _ _ (![0,5,6,7]) (by decide) (by decide)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [repairMatrix,repairLabels,branchMatrix,jointMatrix,quartic,rootsCubic,Function.comp_def] <;> ring

theorem third_raw (a : Fin 8 → R) :
    (fullPacket a).submatrix id thirdSelection=branchMatrix (a ∘ thirdLabels) := by
  have hm : (fullPacket a).submatrix id thirdSelection=jointMatrix (a 3) (a 4)
      (orderedQuartic a {0,1,3,5} (by decide))
      (orderedQuartic a ({0,1,3,5}:Label)ᶜ (by decide)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm,orderedQuartic_enumeration a _ _ (![0,1,3,5]) (by decide) (by decide),
    orderedQuartic_enumeration a _ _ (![2,4,6,7]) (by decide) (by decide)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [thirdLabels,branchMatrix,jointMatrix,quartic,rootsCubic,Function.comp_def] <;> ring

theorem first_weights : ∀ j, weight originalCluster (firstSelection j)=0 := by decide
theorem repair_weights : ∀ j, weight originalCluster (repairSelection j)=0 := by decide
theorem third_weights : (∑ j,weight originalCluster (thirdSelection j))=3 := by decide

def firstUnit (r : R) (b : Fin 8 → R) : R :=
  (b 1-b 0)*(b 1-b 2)*(r^2*b 1-b 3)*(r^2*b 1-b 4)*
    (r^2*b 0-b 5)*(r^2*b 0-b 6)*(r^2*b 0-b 7)
def repairUnit (r : R) (b : Fin 8 → R) : R :=
  (b 5-r^2*b 2)*(b 5-r^2*b 1)*(b 5-b 3)*(b 5-b 4)*
    (b 2-b 0)*(r^2*b 2-b 6)*(r^2*b 2-b 7)

variable [IsDomain R]

theorem first_determinant (r : R) (hr : r≠0) (b : Fin 8 → R) :
    (firstStable r b).det=r^2*firstUnit r b := by
  have h := stable_minor_identity r b originalCluster (by decide) firstSelection
  rw [first_raw,seven_factor_determinant] at h
  simp only [first_weights,Finset.sum_const_zero,pow_zero,mul_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  change r^2*(firstStable r b).det=_
  change r^2*(firstStable r b).det=_ at h
  rw [h]
  simp [branches,originalCluster,branchDet,firstUnit]; ring

theorem repair_stable_determinant (r : R) (hr : r≠0) (b : Fin 8 → R) :
    (repairStable r b).det=repairUnit r b := by
  have h := stable_minor_identity r b originalCluster (by decide) repairSelection
  rw [repair_raw,repair_determinant] at h
  simp only [repair_weights,Finset.sum_const_zero,pow_zero,mul_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  change r^2*(repairStable r b).det=_
  change r^2*(repairStable r b).det=_ at h
  rw [h]
  simp [branches,originalCluster,repairUnit]; ring

theorem third_determinant (r : R) (hr : r≠0) (b : Fin 8 → R) :
    (thirdStable r b).det=r*(branchMatrix (branches r b originalCluster ∘ thirdLabels)).det := by
  have h := stable_minor_identity r b originalCluster (by decide) thirdSelection
  rw [third_raw,third_weights] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  change r^2*(thirdStable r b).det=_
  change r^2*(thirdStable r b).det=_ at h
  rw [h]; ring

variable [IsLocalRing R]

theorem firstUnit_isUnit (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : IsUnit (firstUnit r b) := by
  unfold firstUnit
  apply IsUnit.mul
  · apply IsUnit.mul
    · apply IsUnit.mul
      · apply IsUnit.mul
        · apply IsUnit.mul
          · apply IsUnit.mul
            · exact h.inside_difference 1 0 (by decide) (by decide) (by decide)
            · exact h.inside_difference 1 2 (by decide) (by decide) (by decide)
          · exact scaled_sub_unit r _ _ hr (h.outside_unit 3 (by decide))
        · exact scaled_sub_unit r _ _ hr (h.outside_unit 4 (by decide))
      · exact scaled_sub_unit r _ _ hr (h.outside_unit 5 (by decide))
    · exact scaled_sub_unit r _ _ hr (h.outside_unit 6 (by decide))
  · exact scaled_sub_unit r _ _ hr (h.outside_unit 7 (by decide))

theorem repairUnit_isUnit (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : IsUnit (repairUnit r b) := by
  unfold repairUnit
  apply IsUnit.mul
  · apply IsUnit.mul
    · apply IsUnit.mul
      · apply IsUnit.mul
        · apply IsUnit.mul
          · apply IsUnit.mul
            · exact outside_scaled_sub_unit r _ _ hr (h.outside_unit 5 (by decide))
            · exact outside_scaled_sub_unit r _ _ hr (h.outside_unit 5 (by decide))
          · exact h.outside_difference 5 3 (by decide) (by decide) (by decide)
        · exact h.outside_difference 5 4 (by decide) (by decide) (by decide)
      · exact h.inside_difference 2 0 (by decide) (by decide) (by decide)
    · exact scaled_sub_unit r _ _ hr (h.outside_unit 6 (by decide))
  · exact scaled_sub_unit r _ _ hr (h.outside_unit 7 (by decide))

theorem repair_stable_bijective (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h : Separated b originalCluster) :
    Function.Bijective (repairStable r b).mulVec := by
  apply unit_matrix_bijective
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [repair_stable_determinant r hr0 b]
  exact repairUnit_isUnit r hr b h

theorem full_stable_surjective (r : R) (hr0 : r≠0) (hr : ¬IsUnit r)
    (b : Fin 8 → R) (h : Separated b originalCluster) :
    Function.Surjective (stableFinMatrix r b originalCluster).mulVec := by
  apply PrymUniversal.surjective_of_unit_minor _ (fun j => columnEquiv (repairSelection j))
  have he : (stableFinMatrix r b originalCluster).submatrix id
      (fun j => columnEquiv (repairSelection j))=repairStable r b := by
    ext i j; simp [stableFinMatrix,repairStable,Matrix.submatrix_apply]
  rw [he,repair_stable_determinant r hr0 b]
  exact repairUnit_isUnit r hr b h

theorem third_raw_isUnit (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) :
    IsUnit (branchMatrix (branches r b originalCluster ∘ thirdLabels)).det := by
  rw [seven_factor_determinant]
  simp only [branchDet,Function.comp_apply,thirdLabels]
  change IsUnit ((b 4-b 3)*(b 4-r^2*b 0)*(b 4-r^2*b 1)*(b 4-b 5)*
    (b 3-r^2*b 2)*(b 3-b 6)*(b 3-b 7))
  exact ((((((h.outside_difference 4 3 (by decide) (by decide) (by decide)).mul
    (outside_scaled_sub_unit r _ _ hr (h.outside_unit 4 (by decide)))).mul
    (outside_scaled_sub_unit r _ _ hr (h.outside_unit 4 (by decide)))).mul
    (h.outside_difference 4 5 (by decide) (by decide) (by decide))).mul
    (outside_scaled_sub_unit r _ _ hr (h.outside_unit 3 (by decide)))).mul
    (h.outside_difference 3 6 (by decide) (by decide) (by decide))).mul
    (h.outside_difference 3 7 (by decide) (by decide) (by decide))

variable [IsDiscreteValuationRing R]

theorem first_order (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : addVal R (firstStable r b).det=2*addVal R r := by
  rw [first_determinant r hr0 b,addVal_mul,addVal_pow,
    addVal_eq_zero_iff.mpr (firstUnit_isUnit r hr b h)]
  simp
theorem third_order (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : addVal R (thirdStable r b).det=addVal R r := by
  rw [third_determinant r hr0 b,addVal_mul,addVal_eq_zero_iff.mpr (third_raw_isUnit r hr b h),add_zero]

theorem first_raw_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : addVal R (branchMatrix (branches r b originalCluster)).det=4*addVal R r := by
  have he : (branchMatrix (branches r b originalCluster)).det=r^4*firstUnit r b := by
    rw [seven_factor_determinant]; simp [branchDet,branches,originalCluster,firstUnit]; ring
  rw [he,addVal_mul,addVal_pow,addVal_eq_zero_iff.mpr (firstUnit_isUnit r hr b h)]
  simp

theorem repair_raw_order (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : addVal R (repairMatrix (branches r b originalCluster)).det=2*addVal R r := by
  have he : (repairMatrix (branches r b originalCluster)).det=r^2*repairUnit r b := by
    rw [repair_determinant]; simp [branches,originalCluster,repairUnit]; ring
  rw [he,addVal_mul,addVal_pow,addVal_eq_zero_iff.mpr (repairUnit_isUnit r hr b h)]
  simp

end ArithCoh.Parshin.PrymTriple
