module

public import RequestProject.BaseLinear.FiniteProjectiveModelCore
public import RequestProject.SerreLambda.TwoTermCochainCore
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

/-! The original finite model as the same integer-degree cochain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject
open ArithCoh.SerreLambda

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1}

/-- The actual S4 finite projective model, extended by zero to integer degrees. -/
def finiteProjectiveModelComplex (M : FiniteProjectiveModel R δ) :
    CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain M.d).extend ComplexShape.embeddingUpNat

theorem finiteProjectiveModelComplex_projective (M : FiniteProjectiveModel R δ) (k : ℤ) :
    CategoryTheory.Projective ((finiteProjectiveModelComplex M).X k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    apply CategoryTheory.Projective.of_iso
      ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).symm
    rcases q with _ | _ | q
    · change CategoryTheory.Projective (ModuleCat.of R M.P0)
      infer_instance
    · change CategoryTheory.Projective (ModuleCat.of R M.P1)
      infer_instance
    · change CategoryTheory.Projective (0 : ModuleCat R)
      infer_instance
  · exact ((twoTermCochain M.d).isZero_extend_X ComplexShape.embeddingUpNat k
      (fun q => by change (q : ℤ) ≠ k; omega)).projective

theorem finiteProjectiveModelComplex_isStrictlyLE (M : FiniteProjectiveModel R δ) :
    (finiteProjectiveModelComplex M).IsStrictlyLE (1 : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  apply ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).isZero_iff.mpr
  rcases q with _ | _ | q
  · omega
  · omega
  · exact isZero_zero (ModuleCat R)

theorem finiteProjectiveModelComplex_isKProjective (M : FiniteProjectiveModel R δ) :
    (finiteProjectiveModelComplex M).IsKProjective := by
  letI := finiteProjectiveModelComplex_isStrictlyLE M
  letI (k : ℤ) := finiteProjectiveModelComplex_projective M k
  exact CochainComplex.isKProjective_of_projective (finiteProjectiveModelComplex M) 1

end ArithCoh.PNSerre
