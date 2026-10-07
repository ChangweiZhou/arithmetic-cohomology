module
public import RequestProject.Parshin.PrymBoundary.Quotient
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
variable {R : Type*} [CommRing R] {n : ℕ}

def block (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
  Matrix.fromBlocks A (fun i _ => b i) (fun _ j => c j) (fun _ _ => d)

def schur (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R) : R :=
  d-dotProduct c (A⁻¹.mulVec b)

def schurLinear (A : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    (Fin n ⊕ Fin 1 → R) →ₗ[R] R where
  toFun y := y (.inr 0)-dotProduct c (A⁻¹.mulVec (fun i => y (.inl i)))
  map_add' x y := by
    change x (.inr 0)+y (.inr 0)-dotProduct c
      (A⁻¹.mulVec ((fun i => x (.inl i))+(fun i => y (.inl i))))=_
    rw [Matrix.mulVec_add,dotProduct_add]; ring
  map_smul' t x := by
    change t*x (.inr 0)-dotProduct c (A⁻¹.mulVec (t • (fun i => x (.inl i))))=_
    simp only [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply]; ring

theorem block_even (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R)
    (v : Fin n ⊕ Fin 1 → R) (i : Fin n) :
    (block A b c d).mulVec v (.inl i)=
      A.mulVec (fun j => v (.inl j)) i+b i*v (.inr 0) := by
  simp [block,Matrix.mulVec,Matrix.fromBlocks,dotProduct,Fintype.sum_sum_type,
    Fin.sum_univ_succ]

theorem block_odd (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R)
    (v : Fin n ⊕ Fin 1 → R) :
    (block A b c d).mulVec v (.inr 0)=
      dotProduct c (fun j => v (.inl j))+d*v (.inr 0) := by
  simp [block,Matrix.mulVec,Matrix.fromBlocks,dotProduct,Fintype.sum_sum_type,
    Fin.sum_univ_succ]

theorem schur_image (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R)
    (hA : IsUnit A.det) (v : Fin n ⊕ Fin 1 → R) :
    schurLinear A c ((block A b c d).mulVec v)=schur A b c d*v (.inr 0) := by
  have he : (fun i => (block A b c d).mulVec v (.inl i))=
      A.mulVec (fun j => v (.inl j))+v (.inr 0) • b := by
    ext i; rw [block_even]; simp; ring
  simp only [schurLinear,LinearMap.coe_mk,AddHom.coe_mk,he,block_odd,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A hA,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,schur,smul_eq_mul]
  ring

/-- A unit codimension-one pivot gives a cyclic cokernel constructively. -/
theorem block_image_iff (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R)
    (hA : IsUnit A.det) (y : Fin n ⊕ Fin 1 → R) :
    (∃ v, (block A b c d).mulVec v=y) ↔ schur A b c d ∣ schurLinear A c y := by
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨v (.inr 0),schur_image A b c d hA v⟩
  · rintro ⟨z,hz⟩
    let x := A⁻¹.mulVec ((fun i => y (.inl i))-z • b)
    let v : Fin n ⊕ Fin 1 → R := Sum.elim x (fun _ => z)
    have he : ∀ i, (block A b c d).mulVec v (.inl i)=y (.inl i) := by
      intro i
      rw [block_even]
      change A.mulVec x i+b i*z=y (.inl i)
      simp only [x,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hf := schur_image A b c d hA v
    have hv : v (.inr 0)=z := rfl
    rw [hv,←hz] at hf
    have hy : (fun i => (block A b c d).mulVec v (.inl i))=(fun i => y (.inl i)) := funext he
    change (block A b c d).mulVec v (.inr 0)-
      dotProduct c (A⁻¹.mulVec (fun i => (block A b c d).mulVec v (.inl i)))=
      y (.inr 0)-dotProduct c (A⁻¹.mulVec (fun i => y (.inl i))) at hf
    rw [hy] at hf
    refine ⟨v,funext ?_⟩
    intro i; rcases i with i | i
    · exact he i
    · fin_cases i; exact sub_left_injective hf

def schurQuotient (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R) (d : R) :
    (Fin n ⊕ Fin 1 → R) →ₗ[R] R ⧸ Ideal.span {schur A b c d} :=
  (Ideal.span {schur A b c d}).mkQ.comp (schurLinear A c)

theorem schurQuotient_surjective (A : Matrix (Fin n) (Fin n) R)
    (b c : Fin n → R) (d : R) : Function.Surjective (schurQuotient A b c d) := by
  intro z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Sum.elim (fun _ => 0) (fun _ => s),?_⟩
  change Ideal.Quotient.mk (Ideal.span {schur A b c d})
    (s-dotProduct c (A⁻¹.mulVec (0 : Fin n → R)))=_
  simp

theorem block_range_kernel (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R)
    (d : R) (hA : IsUnit A.det) :
    LinearMap.range (block A b c d).mulVecLin=LinearMap.ker (schurQuotient A b c d) := by
  ext y
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  change (∃ v, (block A b c d).mulVec v=y) ↔
    Ideal.Quotient.mk (Ideal.span {schur A b c d}) (schurLinear A c y)=0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact block_image_iff A b c d hA y

def blockCokernelEquiv (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R)
    (d : R) (hA : IsUnit A.det) :
    ((Fin n ⊕ Fin 1 → R) ⧸ LinearMap.range (block A b c d).mulVecLin) ≃ₗ[R]
      R ⧸ Ideal.span {schur A b c d} :=
  (Submodule.quotEquivOfEq _ _ (block_range_kernel A b c d hA)).trans
    ((schurQuotient A b c d).quotKerEquivOfSurjective (schurQuotient_surjective A b c d))
theorem block_determinant (A : Matrix (Fin n) (Fin n) R) (b c : Fin n → R)
    (d : R) (hA : IsUnit A.det) : (block A b c d).det=A.det*schur A b c d := by
  letI := Matrix.invertibleOfIsUnitDet A hA
  rw [block,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.mul_assoc]
  simp [Matrix.det_fin_one,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_succ,
    schur,dotProduct,Matrix.mulVec]

def pivotMatrix (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) := M.reindex er ec

def pivotA (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) := (pivotMatrix M er ec).toBlocks₁₁

def pivotB (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) (i : Fin n) := pivotMatrix M er ec (.inl i) (.inr 0)
def pivotC (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) (i : Fin n) := pivotMatrix M er ec (.inr 0) (.inl i)
def pivotD (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) := pivotMatrix M er ec (.inr 0) (.inr 0)

theorem pivot_blocks (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) :
    block (pivotA M er ec) (pivotB M er ec) (pivotC M er ec) (pivotD M er ec)=
      pivotMatrix M er ec := by
  ext i j; rcases i with i | i <;> rcases j with j | j
  · rfl
  · fin_cases j; rfl
  · fin_cases i; rfl
  · fin_cases i; fin_cases j; rfl

def reindexCokernelEquiv (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) :
    ((Fin (n+1) → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R]
      ((Fin n ⊕ Fin 1 → R) ⧸ LinearMap.range (pivotMatrix M er ec).mulVecLin) := by
  apply Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft R R er.symm)
  rw [pivotMatrix,Matrix.mulVecLin_reindex]
  simp [LinearMap.range_comp,LinearEquiv.range]

def pivotCokernelEquiv (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) (hA : IsUnit (pivotA M er ec).det) :
    ((Fin (n+1) → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R]
      R ⧸ Ideal.span {schur (pivotA M er ec) (pivotB M er ec) (pivotC M er ec) (pivotD M er ec)} :=
  (reindexCokernelEquiv M er ec).trans
    ((Submodule.quotEquivOfEq _ _ (by rw [pivot_blocks])).trans
      (blockCokernelEquiv _ _ _ _ hA))

theorem span_eq_of_order_eq [IsDomain R] [IsDiscreteValuationRing R] (a b : R)
    (h : IsDiscreteValuationRing.addVal R a=IsDiscreteValuationRing.addVal R b) :
    Ideal.span {a}=Ideal.span {b} := by
  ext x
  simp only [Ideal.mem_span_singleton,←IsDiscreteValuationRing.addVal_le_iff_dvd,h]

theorem pivot_schur_order [IsDomain R] [IsDiscreteValuationRing R]
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) (hA : IsUnit (pivotA M er ec).det) :
    IsDiscreteValuationRing.addVal R
      (schur (pivotA M er ec) (pivotB M er ec) (pivotC M er ec) (pivotD M er ec))=
      IsDiscreteValuationRing.addVal R M.det := by
  have he := block_determinant (pivotA M er ec) (pivotB M er ec)
    (pivotC M er ec) (pivotD M er ec) hA
  rw [pivot_blocks,pivotMatrix,Matrix.det_reindex] at he
  have hu : IsUnit ((Equiv.Perm.sign (ec.trans er.symm)) : R) :=
    ((Equiv.Perm.sign (ec.trans er.symm)).isUnit).map (Int.castRingHom R)
  have hv := congrArg (IsDiscreteValuationRing.addVal R) he
  simpa [IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hA] using hv.symm

def pivotPowerCokernelEquiv [IsDomain R] [IsDiscreteValuationRing R]
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (er ec : Fin (n+1) ≃ (Fin n ⊕ Fin 1)) (hA : IsUnit (pivotA M er ec).det)
    (r : R) (k : ℕ) (hdet : IsDiscreteValuationRing.addVal R M.det=k*IsDiscreteValuationRing.addVal R r) :
    ((Fin (n+1) → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {r^k} :=
  (pivotCokernelEquiv M er ec hA).trans (Submodule.quotEquivOfEq _ _
    (span_eq_of_order_eq _ _ (by rw [pivot_schur_order M er ec hA,hdet,
      IsDiscreteValuationRing.addVal_pow]; simp)))

end ArithCoh.Parshin.PrymTriple
