module

public import RequestProject.Archimedean.ProjectiveCoordinateGeneration

/-! Remove the denominator coordinate from the already proved actual
coordinate generators. The original full generation theorem is reused. -/

@[expose] public noncomputable section

open MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 theorem coordinateFraction_self (i : Fin (N + 1)) :
    coordinateFraction R N i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [coordinateFraction, Away.val_mk, Localization.mk_self_mk]

 theorem coordinateFractions_complement_adjoin_top (i : Fin (N + 1)) :
    Algebra.adjoin (grading R N 0)
      (Set.range (fun j : {j : Fin (N + 1) // j ≠ i} => coordinateFraction R N i j.val)) = ⊤ := by
  classical
  apply top_unique
  rw [← coordinateFraction_adjoin_top R N i, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst j
    rw [coordinateFraction_self]
    exact one_mem _
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩

end ArithCoh.Projective
