module

public import RequestProject.PNSerreDuality.TwistSumLaurent

/-! Matrix functoriality for the actual Laurent coordinates of twist sums.
The proof evaluates the genuine composite on a single monomial section
and cancels that Laurent monomial by its explicit inverse. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Laurent ArithCoh.TwistGeneration
  ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ}
variable {A B C : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {nA : A → ℤ} {nB : B → ℤ} {nC : C → ℤ}

/-- Composition of genuine sheaf maps becomes ordinary polynomial matrix
multiplication in the fixed Laurent coordinates. -/
theorem twistSumMat_comp
    (f : twistSum R N nA ⟶ twistSum R N nB)
    (g : twistSum R N nB ⟶ twistSum R N nC) (c : C) (a : A) :
    toLaurentAlg (twistSumMat R N (f ≫ g) c a) =
      ∑ b, toLaurentAlg (twistSumMat R N g c b) *
        toLaurentAlg (twistSumMat R N f b a) := by
  have hI : ({0} : Finset (Fin (N + 1))).Nonempty := singleton_nonempty 0
  have hadm : Adm (nA a) {0} (Finsupp.single (e0 (N := N) (nA a)) (1 : R)) := by
    intro β hβ
    have hβ' := mem_singleton.1 (Finsupp.support_single_subset hβ)
    subst hβ'
    refine ⟨by simp [e0], fun i hi => ?_⟩
    rw [mem_singleton]
    by_contra h
    have := mem_neg.1 hi
    simp [e0, h] at this
  obtain ⟨s, hs⟩ := (mem_range_Λ_iff (nA a) hI _).2 hadm
  set t := (twistSumι R N nA a).app _ s with ht
  have hπ : ∀ b, Λ (nA b) hI ((twistSumπ R N nA b).app _ t) =
      if b = a then Finsupp.single (e0 (N := N) (nA a)) (1 : R) else 0 := by
    intro b
    rw [ht, ← modules_comp_app]
    by_cases hb : b = a
    · subst hb
      rw [twistSumι_π_self, if_pos rfl, ← hs]
      rfl
    · rw [twistSumι_π_ne nA (Ne.symm hb), if_neg hb]
      change Λ (nA b) hI 0 = 0
      exact map_zero _
  have hsingle :
      Λ (nC c) hI ((twistSumπ R N nC c).app _ ((f ≫ g).app _ t)) =
        toLaurentAlg (twistSumMat R N (f ≫ g) c a) *
          AddMonoidAlgebra.single (e0 (N := N) (nA a)) (1 : R) := by
    rw [Λ_twistSumMap (f ≫ g) hI]
    simp_rw [hπ]
    rw [sum_eq_single a]
    · rw [if_pos rfl]
      rfl
    · intro b _ hb
      rw [if_neg hb, toLaurentAlg_zero, mul_zero]
    · intro ha
      exact absurd (mem_univ a) ha
  have hcomp := Λ_twistSumMap g hI (f.app _ t) c
  simp_rw [Λ_twistSumMap f hI, hπ] at hcomp
  have hsum :
      (∑ b, toLaurentAlg (twistSumMat R N g c b) *
        toLaurentAlg (∑ a', toLaurentAlg (twistSumMat R N f b a') *
          toLaurentAlg (if a' = a then
            Finsupp.single (e0 (N := N) (nA a)) (1 : R) else 0))) =
      (∑ b, toLaurentAlg (twistSumMat R N g c b) *
        toLaurentAlg (twistSumMat R N f b a)) *
          AddMonoidAlgebra.single (e0 (N := N) (nA a)) (1 : R) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single a]
    · rw [if_pos rfl, mul_assoc]
      rfl
    · intro a' _ ha'
      rw [if_neg ha', toLaurentAlg_zero, mul_zero]
    · intro ha
      exact absurd (mem_univ a) ha
  rw [hsum] at hcomp
  have h := hsingle.symm.trans hcomp
  have hc := congrArg
    (· * AddMonoidAlgebra.single (e0 (N := N) (-(nA a))) (1 : R)) h
  simpa only [mul_assoc, monomial0_mul_inv, mul_one] using hc

/-- A strict sheaf square gives exactly its matrix square, with the two
actual intermediate ranks. There is no extra trace-compatibility premise. -/
theorem twistSumMat_square
    {D : Type} [Fintype D] [DecidableEq D] {nD : D → ℤ}
    (f : twistSum R N nA ⟶ twistSum R N nB)
    (g : twistSum R N nB ⟶ twistSum R N nD)
    (f' : twistSum R N nA ⟶ twistSum R N nC)
    (g' : twistSum R N nC ⟶ twistSum R N nD)
    (h : f ≫ g = f' ≫ g') (d : D) (a : A) :
    (∑ b, toLaurentAlg (twistSumMat R N g d b) *
      toLaurentAlg (twistSumMat R N f b a)) =
      ∑ c, toLaurentAlg (twistSumMat R N g' d c) *
        toLaurentAlg (twistSumMat R N f' c a) := by
  rw [← twistSumMat_comp, ← twistSumMat_comp, h]

end ArithCoh.SerreLambda
