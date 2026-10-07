module
public import RequestProject.Parshin.PrymTriple.Examples
public import RequestProject.Parshin.PrymTriple.PolynomialColumns
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

def rowFirst : Fin 6 ≃ (Fin 5 ⊕ Fin 1) where
  toFun := ![.inr 0,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4]
  invFun := Sum.elim (![1,2,3,4,5]) (fun _ => 0)
  left_inv := by decide
  right_inv := by decide
def colFirst : Fin 6 ≃ (Fin 5 ⊕ Fin 1) where
  toFun := ![.inl 0,.inl 1,.inl 2,.inr 0,.inl 3,.inl 4]
  invFun := Sum.elim (![0,1,2,4,5]) (fun _ => 3)
  left_inv := by decide
  right_inv := by decide
def rowThird : Fin 6 ≃ (Fin 5 ⊕ Fin 1) where
  toFun := ![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4]
  invFun := Sum.elim (![0,1,2,3,5]) (fun _ => 4)
  left_inv := by decide
  right_inv := by decide
def colThird : Fin 6 ≃ (Fin 5 ⊕ Fin 1) where
  toFun := ![.inl 0,.inr 0,.inl 1,.inl 2,.inl 3,.inl 4]
  invFun := Sum.elim (![0,2,3,4,5]) (fun _ => 1)
  left_inv := by decide
  right_inv := by decide

def firstPivot (r : R) (b : Fin 8 → R) :=
  (firstStable r b).submatrix (Fin.succAbove 0) (Fin.succAbove 3)

theorem first_pivot_raw (r : R) (b : Fin 8 → R) :
    firstPivot r b=(branchMatrix (branches r b originalCluster)).submatrix
      (Fin.succAbove 0) (Fin.succAbove 3) := by
  rw [←first_raw]
  ext i j
  have hi : Fin.succAbove 0 i≠(0:Fin 6) := Fin.succAbove_ne 0 i
  simp [firstPivot,firstStable,Matrix.submatrix_apply,stablePacket,stableColumn,hi,first_weights]

theorem first_pivot_zero_det (b : Fin 8 → R) :
    ((branchMatrix (branches 0 b originalCluster)).submatrix
      (Fin.succAbove 0) (Fin.succAbove 3)).det=b 5*b 6*b 7 := by
  simp [branches,originalCluster,branchMatrix,jointMatrix,quartic,rootsCubic,
    Matrix.det_succ_row_zero,Matrix.det_fin_one,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.predAbove]
  ring

theorem branches_map {S : Type*} [CommRing S] (f : R →+* S) (r : R) (b : Fin 8 → R) (C : Label) :
    f ∘ branches r b C=branches (f r) (f ∘ b) C := by ext i; simp [branches]; split_ifs <;> simp

theorem first_pivot_unit [IsLocalRing R] (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : IsUnit (firstPivot r b).det := by
  rw [first_pivot_raw]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have hr0 : IsLocalRing.residue R r=0 := by
    by_contra hn; exact hr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  rw [RingHom.map_det]
  have he : ((branchMatrix (branches r b originalCluster)).submatrix
      (Fin.succAbove 0) (Fin.succAbove 3)).map (IsLocalRing.residue R)=
      (branchMatrix (branches 0 (IsLocalRing.residue R ∘ b) originalCluster)).submatrix
        (Fin.succAbove 0) (Fin.succAbove 3) := by
    rw [←Matrix.submatrix_map,branchMatrix_map,branches_map,hr0]
  change (((branchMatrix (branches r b originalCluster)).submatrix
    (Fin.succAbove 0) (Fin.succAbove 3)).map (IsLocalRing.residue R)).det≠0
  rw [he,first_pivot_zero_det]
  have hu : IsUnit (b 5*b 6*b 7) :=
    ((h.outside_unit 5 (by decide)).mul (h.outside_unit 6 (by decide))).mul
      (h.outside_unit 7 (by decide))
  simpa using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu

theorem first_pivot_reindex (r : R) (b : Fin 8 → R) :
    pivotA (firstStable r b) rowFirst colFirst=firstPivot r b := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def thirdNormalized (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R := fun i j =>
  if i=0 then ![b 3*b 4,0,0,r^2*b 0*b 1*b 3*b 5,b 2*b 4*b 6*b 7,0] j
  else branchMatrix (branches r b originalCluster ∘ thirdLabels) i j*r^(![2,1,0,0,0,0] j)

theorem third_frame (r : R) (b : Fin 8 → R) :
    targetFrame r*thirdNormalized r b=
      branchMatrix (branches r b originalCluster ∘ thirdLabels)*Matrix.diagonal
        (fun j => r^(![2,1,0,0,0,0] j)) := by
  ext i j; simp only [targetFrame,Matrix.diagonal_mul,Matrix.mul_diagonal,thirdNormalized]
  by_cases hi : i=0
  · subst i; fin_cases j <;>
      simp [branches,originalCluster,thirdLabels,branchMatrix,jointMatrix,quartic,rootsCubic] <;> ring
  · simp [hi]

theorem third_weights_pointwise : ∀ j, weight originalCluster (thirdSelection j)=![2,1,0,0,0,0] j := by decide

theorem third_normalized [IsDomain R] (r : R) (hr : r≠0) (b : Fin 8 → R) :
    thirdStable r b=thirdNormalized r b := by
  have hf : targetFrame r*thirdStable r b=
      branchMatrix (branches r b originalCluster ∘ thirdLabels)*Matrix.diagonal
        (fun j => r^(![2,1,0,0,0,0] j)) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 6) PacketIndex R => M i (thirdSelection j))
      (integral_frame_identity r b originalCluster (by decide))
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,targetFrame] at h ⊢
    change _=(fullPacket (branches r b originalCluster)).submatrix id thirdSelection i j*_ at h
    simpa only [third_raw,third_weights_pointwise] using h
  have he : targetFrame r*thirdStable r b=targetFrame r*thirdNormalized r b := hf.trans (third_frame r b).symm
  ext i j
  have h := congrArg (fun M => M i j) he
  simp only [targetFrame,Matrix.diagonal_mul] at h
  by_cases hi : i=0
  · subst i; simp only [if_pos rfl] at h; exact mul_left_cancel₀ (pow_ne_zero 2 hr) h
  · simpa [hi] using h

def thirdPivot (r : R) (b : Fin 8 → R) :=
  (thirdNormalized r b).submatrix (Fin.succAbove 4) (Fin.succAbove 1)

theorem third_pivot_zero_det (b : Fin 8 → R) :
    (thirdPivot 0 b).det=b 3^3*b 4^2*b 6*b 7*(b 4-b 5) := by
  simp [thirdPivot,thirdNormalized,branches,originalCluster,thirdLabels,branchMatrix,jointMatrix,
    quartic,rootsCubic,Matrix.det_succ_row_zero,Matrix.det_fin_one,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.predAbove]
  ring

theorem thirdNormalized_map {S : Type*} [CommRing S] (f : R →+* S) (r : R) (b : Fin 8 → R) :
    (thirdNormalized r b).map f=thirdNormalized (f r) (f ∘ b) := by
  ext i j
  by_cases hi : i=0
  · subst i; fin_cases j <;> simp [thirdNormalized]
  · have hm := congrArg (fun M => M i j) (branchMatrix_map f (branches r b originalCluster ∘ thirdLabels))
    have he : f ∘ (branches r b originalCluster ∘ thirdLabels)=
        branches (f r) (f ∘ b) originalCluster ∘ thirdLabels := by
      rw [←Function.comp_assoc,branches_map]
    rw [he] at hm
    simpa [thirdNormalized,hi] using
      congrArg (fun x => x*(f r)^(![2,1,0,0,0,0] j)) hm

variable [IsDomain R] [IsLocalRing R]

theorem third_pivot_unit (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) : IsUnit (thirdPivot r b).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have hr0 : IsLocalRing.residue R r=0 := by
    by_contra hn; exact hr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  rw [RingHom.map_det]
  change (((thirdNormalized r b).submatrix (Fin.succAbove 4) (Fin.succAbove 1)).map _).det≠0
  rw [←Matrix.submatrix_map,thirdNormalized_map,hr0]
  change (thirdPivot 0 (IsLocalRing.residue R ∘ b)).det≠0
  rw [third_pivot_zero_det]
  have hu : IsUnit (b 3^3*b 4^2*b 6*b 7*(b 4-b 5)) :=
    (((((h.outside_unit 3 (by decide)).pow 3).mul ((h.outside_unit 4 (by decide)).pow 2)).mul
      (h.outside_unit 6 (by decide))).mul (h.outside_unit 7 (by decide))).mul
      (h.outside_difference 4 5 (by decide) (by decide) (by decide))
  simpa [map_mul,map_pow,map_sub] using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu

theorem third_pivot_reindex (r : R) (hr : r≠0) (b : Fin 8 → R) :
    pivotA (thirdStable r b) rowThird colThird=thirdPivot r b := by
  rw [third_normalized r hr b]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

variable [IsDiscreteValuationRing R]

def firstCokernelEquiv (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) :
    ((Fin 6 → R) ⧸ LinearMap.range (firstStable r b).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {r^2} :=
  pivotPowerCokernelEquiv _ rowFirst colFirst
    (by rw [first_pivot_reindex]; exact first_pivot_unit r hr b h) r 2 (first_order r hr0 hr b h)
def thirdCokernelEquiv (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) :
    ((Fin 6 → R) ⧸ LinearMap.range (thirdStable r b).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {r} := by
  exact (pivotPowerCokernelEquiv (thirdStable r b) rowThird colThird
    (by rw [third_pivot_reindex r hr0 b]; exact third_pivot_unit r hr b h)
    r 1 (by simpa using third_order r hr0 hr b h)).trans
      (Submodule.quotEquivOfEq _ _ (by rw [pow_one]))

theorem first_length (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (firstStable r b).mulVecLin)=2*addVal R r := by
  rw [(firstCokernelEquiv r hr0 hr b h).length_eq,quotient_length _ (pow_ne_zero 2 hr0),addVal_pow]
  simp

theorem third_length (r : R) (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b originalCluster) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (thirdStable r b).mulVecLin)=addVal R r := by
  rw [(thirdCokernelEquiv r hr0 hr b h).length_eq,quotient_length r hr0]

end ArithCoh.Parshin.PrymTriple
