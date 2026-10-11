module

public import RequestProject.Archimedean.ProjectiveComplementOrientation
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Action of the actual complementary permutation minor on the naturally
ordered coordinates. This supplies the ordering in the projective Jacobian. -/

@[expose] public noncomputable section

open Matrix Equiv
namespace ArithCoh.Projective

 def projectiveComplementImage {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (i j : Fin (N + 1)) (h : σ j = i) (a : Fin N) :
    {l : Fin (N + 1) // l ≠ i} :=
  ⟨σ (j.succAbove a), by
    intro he
    exact j.succAbove_ne a (σ.injective (he.trans h.symm))⟩

 theorem projectiveComplementPermutationMatrix_smul_sum
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (i j : Fin (N + 1)) (h : σ j = i)
    (v : {l : Fin (N + 1) // l ≠ i} → M) (a : Fin N) :
    (∑ b, projectiveComplementPermutationMatrix R N σ i j a b •
      v (finSuccAboveEquiv i b)) =
      v (projectiveComplementImage σ i j h a) := by
  classical
  let k := projectiveComplementImage σ i j h a
  have hQ (b : Fin N) : projectiveComplementPermutationMatrix R N σ i j a b =
      if finSuccAboveEquiv i b = k then 1 else 0 := by
    change (if σ (j.succAbove a) = i.succAbove b then (1 : R) else 0) = _
    congr 1
    apply propext
    constructor
    · intro he
      exact Subtype.ext he.symm
    · intro he
      exact (congrArg Subtype.val he).symm
  simp_rw [hQ, ite_smul, one_smul, zero_smul]
  calc
    (∑ b, if finSuccAboveEquiv i b = k then v (finSuccAboveEquiv i b) else 0) =
        ∑ l, if l = k then v l else 0 :=
      (finSuccAboveEquiv i).sum_comp (fun l => if l = k then v l else 0)
    _ = v k := by simp

end ArithCoh.Projective
