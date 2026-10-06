module
public import RequestProject.Parshin.PrymMixed.CRT
public import RequestProject.Parshin.PrymMixed.Determinantal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMixed
open PrymBoundary
variable {R : Type*} [CommRing R]

def evaluationCoordinates (a b : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,a,a^2,a^3,a^4,0;1,b,b^2,b^3,b^4,0;0,0,1,0,0,0;
     0,0,0,1,0,0;0,0,0,0,1,0;0,0,0,0,0,1]

theorem evaluationCoordinates_det (a b : R) : (evaluationCoordinates a b).det=b-a := by
  simp [evaluationCoordinates,Matrix.det_succ_row_zero,Matrix.det_fin_one,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.predAbove]
  ring

theorem coordinate_evaluations (a b : R) (v : Six R) :
    (evaluationCoordinates a b).mulVec v 0=evaluate a v ∧
    (evaluationCoordinates a b).mulVec v 1=evaluate b v := by
  constructor <;> simp [evaluationCoordinates,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,evaluate] <;> ring

theorem determinant_mem_first_row {n : ℕ} (I : Ideal R)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (h : ∀ j, M 0 j ∈ I) : M.det ∈ I := by
  rw [Matrix.det_succ_row_zero]
  apply I.sum_mem
  intro j _
  exact I.mul_mem_right _ (I.mul_mem_left _ (h j))

theorem determinant_mem_two_rows (I J : Ideal R) (M : Matrix (Fin 6) (Fin 6) R)
    (hI : ∀ j, M 0 j ∈ I) (hJ : ∀ j, M 1 j ∈ J) : M.det ∈ I*J := by
  rw [Matrix.det_succ_row_zero]
  apply (I*J).sum_mem
  intro j _
  apply Ideal.mul_mem_mul (I.mul_mem_left _ (hI j))
  apply determinant_mem_first_row
  intro k
  simpa [Matrix.submatrix_apply,Fin.succAbove,Fin.predAbove] using hJ (Fin.succAbove j k)

/-- Determinantal product proved directly from evaluation coordinates and
image determinants, without assuming Fitting invariance or a Smith form. -/
theorem raw_image_determinant_ideal (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) :
    imageDetIdeal (rawImage a)=evaluationIdeal a (a r)*evaluationIdeal a (a s) := by
  let T := evaluationCoordinates (a r) (a s)
  have ht : T.det=a s-a r := evaluationCoordinates_det _ _
  have hunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det _).mpr (ht.symm ▸ hab)
  obtain ⟨U,hU⟩ := hab
  have hab : IsUnit (a s-a r) := hU ▸ U.isUnit
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨H,hH,rfl⟩
    have hTH : (T*H).det ∈ evaluationIdeal a (a r)*evaluationIdeal a (a s) := by
      apply determinant_mem_two_rows
      · intro j
        have hh := (coordinate_evaluations (a r) (a s) (H.col j)).1
        change (T*H) 0 j=evaluate (a r) (H.col j) at hh
        rw [hh]
        exact raw_evaluation_mem a _ _ (hH j)
      · intro j
        have hh := (coordinate_evaluations (a r) (a s) (H.col j)).2
        change (T*H) 1 j=evaluate (a s) (H.col j) at hh
        rw [hh]
        exact raw_evaluation_mem a _ _ (hH j)
    have hi := (evaluationIdeal a (a r)*evaluationIdeal a (a s)).mul_mem_left
      (↑U⁻¹ : R) hTH
    rw [Matrix.det_mul,ht,←hU,←mul_assoc] at hi
    simpa using hi
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    let N : Matrix (Fin 6) (Fin 6) R := Matrix.diagonal ![x,y,1,1,1,1]
    let H := T⁻¹*N
    have he : T*H=N := by
      dsimp [H]
      rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hunit),Matrix.one_mul]
    have hH : ∀ j, H.col j ∈ rawImage a := by
      intro j
      rw [raw_image_iff a r s hrs hab]
      have h0 := congrArg (fun M : Matrix (Fin 6) (Fin 6) R => M 0 j) he
      have h1 := congrArg (fun M : Matrix (Fin 6) (Fin 6) R => M 1 j) he
      change (T*H) 0 j=N 0 j at h0
      change (T*H) 1 j=N 1 j at h1
      have he0 := (coordinate_evaluations (a r) (a s) (H.col j)).1
      have he1 := (coordinate_evaluations (a r) (a s) (H.col j)).2
      change (T*H) 0 j=evaluate (a r) (H.col j) at he0
      change (T*H) 1 j=evaluate (a s) (H.col j) at he1
      rw [←he0,←he1,h0,h1]
      fin_cases j <;> simp [N,Matrix.diagonal_apply,hx,hy]
    have hd := det_mem_imageIdeal (rawImage a) H hH
    have hprod := (imageDetIdeal (rawImage a)).mul_mem_left T.det hd
    rw [←Matrix.det_mul,he] at hprod
    simpa [N,Matrix.det_diagonal,Fin.prod_univ_succ] using hprod

/-- Reindex the 189 genuine columns, without restricting their mixed minors. -/
def columnEquiv : PacketIndex ≃ Fin 189 :=
  (Fintype.equivFin PacketIndex).trans (finCongr packet_column_count)
def fullFinMatrix (a : Fin 8 → R) : Matrix (Fin 6) (Fin 189) R :=
  (fullPacket a).submatrix id columnEquiv.symm

theorem fullFin_image (a : Fin 8 → R) :
    LinearMap.range (fullFinMatrix a).mulVecLin=rawImage a := by
  rw [←full_image_compression,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  congr 1
  ext v
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨columnEquiv.symm j,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨columnEquiv j,by ext i; simp [fullFinMatrix,Matrix.col,Matrix.submatrix_apply]⟩

theorem full_minor_ideal_product (a : Fin 8 → R) (r s : Fin 8) (hrs : r ≠ s)
    (hab : IsUnit (a s-a r)) :
    Envelope.minorIdeal (fullFinMatrix a)=evaluationIdeal a (a r)*evaluationIdeal a (a s) := by
  rw [minorIdeal_eq_imageIdeal,fullFin_image,raw_image_determinant_ideal a r s hrs hab]
end ArithCoh.Parshin.PrymMixed
