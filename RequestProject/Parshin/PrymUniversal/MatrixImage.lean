module
public import RequestProject.Parshin.PrymUniversal.Frames
public import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R] {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem coefficient_matrix_image (p : J → R[X]) :
    LinearMap.range (Matrix.mulVecLin (fun i j => (p j).coeff i.val : Matrix (Fin d) J R))=
      (Submodule.span R (Set.range p)).map (toFn d) := by
  rw [Matrix.range_mulVecLin,Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨p j,⟨j,rfl⟩,rfl⟩
  · rintro ⟨f,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩

theorem span_reindex {J' : Type*} (e : J' ≃ J) (p : J → R[X]) :
    Submodule.span R (Set.range (p ∘ e))=Submodule.span R (Set.range p) := by
  have he : Set.range (p ∘ e)=Set.range p := by
    ext f
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨e j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨e.symm j,by simp⟩
  rw [he]

/-- A bounded polynomial generating family gives an actual coefficient
matrix; coverage is transported by a proved linear map. -/
theorem coefficient_matrix_surjective (p : J → R[X])
    (hspan : Submodule.span R (Set.range p)=degreeLT R d) :
    Function.Surjective (Matrix.mulVec (fun i j => (p j).coeff i.val : Matrix (Fin d) J R)) := by
  let M : Matrix (Fin d) J R := fun i j => (p j).coeff i.val
  have hm (f : R[X]) (hf : f∈Submodule.span R (Set.range p)) :
      (toFn d f)∈LinearMap.range M.mulVecLin := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      refine ⟨Pi.single j 1,?_⟩
      ext i
      simp [M,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,toFn,lcoeff_apply,Matrix.col]
    | zero => simpa using (LinearMap.range M.mulVecLin).zero_mem
    | add f g hf hg ihf ihg => simpa using (LinearMap.range M.mulVecLin).add_mem ihf ihg
    | smul c f hf ih => simpa only [map_smul] using (LinearMap.range M.mulVecLin).smul_mem c ih
  intro v
  let f := (degreeLTEquiv R d).symm v
  have hf : f.val∈Submodule.span R (Set.range p) := hspan.symm ▸ f.property
  obtain ⟨u,hu⟩ := hm f.val hf
  refine ⟨u,?_⟩
  have he : toFn d f.val=v := by
    have h := (degreeLTEquiv R d).apply_symm_apply v
    exact h
  exact hu.trans he

/-- Cauchy--Binet constructs a nonzero maximal minor from a right inverse. -/
theorem nonzero_minor_of_surjective {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (h : Function.Surjective A.mulVec) :
    ∃ s : Fin r → Fin m, (A.submatrix id s).det≠0 := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  by_contra hnone
  have hz : ∀ s : Fin r → Fin m, (A.submatrix id s).det=0 := by simpa using hnone
  have hd := congrArg Matrix.det hB
  rw [Envelope.rectangular_cauchy_binet] at hd
  simp [hz] at hd

/-- A unit maximal minor gives surjectivity in every target rank. -/
theorem surjective_of_unit_minor {r : ℕ} (A : Matrix (Fin r) J R)
    (s : Fin r → J) (h : IsUnit (A.submatrix id s).det) : Function.Surjective A.mulVec := by
  intro y
  have hi : IsUnit (A.submatrix id s) := (Matrix.isUnit_iff_isUnit_det _).mpr h
  obtain ⟨p,hp⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hi) y
  refine ⟨∑ k : Fin r, p k • (Pi.single (s k) (1 : R) : J → R),?_⟩
  change A.mulVecLin _=y
  rw [map_sum]
  simp_rw [map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rw [←hp]
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Finset.sum_apply,mul_comm]
end ArithCoh.Parshin.PrymUniversal
