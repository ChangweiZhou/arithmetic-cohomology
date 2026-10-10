import RequestProject.Parshin.PicardXLH.Cokernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLH
variable {R : Type*} [CommRing R]

def reducedMatrix (s : R) : Matrix (Fin 2) (Fin 2) R := Matrix.diagonal (fun _=>s)

def petriMatrix (s : R) : Matrix (Fin 4⊕Fin 2) (Fin 4⊕Fin 2) R :=
  Matrix.fromBlocks 1 0 0 (reducedMatrix s)

def flatten (x : PetriCoordinates R) : (Fin 4⊕Fin 2)→R := Sum.elim x.1 x.2

/-- Actual matrix representation of the previously constructed multiplication. -/
theorem petri_matrix_representation (s : R) (x : PetriCoordinates R) :
    (petriMatrix s).mulVec (flatten x)=flatten (petriMul s x) := by
  funext j
  cases j <;> simp [petriMatrix,flatten,Matrix.fromBlocks_mulVec,reducedMatrix,
    Matrix.mulVec_diagonal,petriMul]

lemma reduced_det (s : R) : (reducedMatrix s).det=s^2 := by
  simp [reducedMatrix,Matrix.det_fin_two,pow_two]

theorem petri_matrix_det (s : R) : (petriMatrix s).det=s^2 := by
  rw [petriMatrix,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,reduced_det,one_mul]

def tailInclusion : (Fin 2→R) →ₗ[R] PetriCoordinates R where
  toFun x := (0,x)
  map_add' := by intros;simp
  map_smul' := by intros;simp

def reducedProjection (s : R) : (Fin 2→R) →ₗ[R] ResiduePair s :=
  (cokernelProjection s).comp tailInclusion

lemma reduced_projection_surjective (s : R) : Function.Surjective (reducedProjection s) := by
  intro y
  obtain ⟨x,hx⟩ := projection_surjective s y
  exact ⟨x.2,hx⟩

/-- The reduced matrix is a proved presentation of the same residue pair. -/
theorem reduced_projection_kernel (s : R) :
    LinearMap.ker (reducedProjection s)=LinearMap.range (reducedMatrix s).mulVecLin := by
  ext y
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hy
    have hm : tailInclusion y ∈ LinearMap.ker (cokernelProjection s) := hy
    rw [projection_kernel] at hm
    obtain ⟨x,hx⟩ := hm
    refine ⟨x.2,?_⟩
    have hh := congrArg Prod.snd hx
    simpa [reducedMatrix,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,petriMul,tailInclusion] using hh
  · rintro ⟨x,rfl⟩
    ext j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨x j,by simp [reducedProjection,cokernelProjection,tailInclusion,reducedMatrix,
      Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,mul_comm]⟩

def reducedCokernelEquiv (s : R) :
    ((Fin 2→R) ⧸ LinearMap.range (reducedMatrix s).mulVecLin) ≃ₗ[R] ResiduePair s :=
  (Submodule.quotEquivOfEq _ _ (reduced_projection_kernel s).symm).trans
    ((reducedProjection s).quotKerEquivOfSurjective (reduced_projection_surjective s))

/-- Explicit determinantal ideals of the reduced two-relation presentation.
No separate theorem of presentation-independence for Fitting ideals is asserted. -/
def presentationFitt0 (s : R) : Ideal R := Ideal.span {(reducedMatrix s).det}
def presentationFitt1 (s : R) : Ideal R :=
  Ideal.span (Set.range (fun ij : Fin 2×Fin 2=>reducedMatrix s ij.1 ij.2))
def presentationFitt2 (s : R) : Ideal R :=
  Ideal.span {((0 : Matrix (Fin 0) (Fin 0) R).det)}

theorem presentation_fitt_zero (s : R) : presentationFitt0 s=Ideal.span {s^2} := by
  rw [presentationFitt0,reduced_det]

theorem presentation_fitt_one (s : R) : presentationFitt1 s=Ideal.span {s} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    by_cases hij : i=j
    · subst j;simpa [reducedMatrix] using Ideal.mem_span_singleton_self s
    · simp [reducedMatrix,Matrix.diagonal,hij]
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _=s)
    apply Ideal.subset_span
    exact ⟨(0,0),by simp [reducedMatrix]⟩

theorem presentation_fitt_two (s : R) : presentationFitt2 s=⊤ := by
  simp [presentationFitt2,Matrix.det_isEmpty,Ideal.span_singleton_one]

end ArithCoh.Parshin.PicardXLH
