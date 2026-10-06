module
public import RequestProject.Parshin.Envelope.CauchyBinet
public import RequestProject.Parshin.Envelope.Finite
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators Set.powersetCard
namespace ArithCoh.Parshin.PrymMixed
variable {R : Type*} [CommRing R]

/-- Determinants of all ordered families of six elements of a submodule. -/
def imageDetIdeal (L : Submodule R (Fin 6 → R)) : Ideal R :=
  Ideal.span {d | ∃ M : Matrix (Fin 6) (Fin 6) R,
    (∀ j, M.col j ∈ L) ∧ M.det=d}

theorem det_mem_imageIdeal (L : Submodule R (Fin 6 → R))
    (M : Matrix (Fin 6) (Fin 6) R) (hM : ∀ j, M.col j ∈ L) : M.det ∈ imageDetIdeal L :=
  Ideal.subset_span ⟨M,hM,rfl⟩

/-- The determinant ideal depends on the actual image, not on a chosen
presentation. Cauchy--Binet proves this without a Fitting-ideal axiom. -/
theorem minorIdeal_eq_imageIdeal {m : ℕ} (A : Matrix (Fin 6) (Fin m) R) :
    Envelope.minorIdeal A=imageDetIdeal (LinearMap.range A.mulVecLin) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    apply det_mem_imageIdeal
    intro j
    refine ⟨Pi.single (s j) 1,?_⟩
    ext i
    simp [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col,Matrix.submatrix_apply]
  · apply Ideal.span_le.mpr
    rintro _ ⟨M,hM,rfl⟩
    choose p hp using hM
    let B : Matrix (Fin m) (Fin 6) R := fun i j => p j i
    have he : A*B=M := by
      ext i j
      exact congrFun (hp j) i
    rw [←he,Envelope.rectangular_cauchy_binet]
    apply Ideal.sum_mem
    intro s _
    apply (Envelope.minorIdeal A).mul_mem_right
    exact Ideal.subset_span (Set.mem_range.mpr ⟨Envelope.selection s,rfl⟩)
end ArithCoh.Parshin.PrymMixed
