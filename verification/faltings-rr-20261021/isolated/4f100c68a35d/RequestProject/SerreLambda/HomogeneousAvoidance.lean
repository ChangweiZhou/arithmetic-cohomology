import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Homogeneous prime avoidance and finite subsets of `Proj`

The argument uses products and equal-degree powers. It has no assumption on
field cardinality. This is the homogeneous prime-avoidance argument of Stacks
00JS, followed by the canonical-Proj special case of Stacks 01ZY.
-/

section
noncomputable section

open AlgebraicGeometry

namespace ArithCoh.SerreLambda

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Failure of containment of homogeneous ideals is witnessed homogeneously. -/
theorem exists_homogeneous_mem_notMem (I P : HomogeneousIdeal 𝒜) (h : ¬ I ≤ P) :
    ∃ (n : ℕ) (x : A), x ∈ 𝒜 n ∧ x ∈ I ∧ x ∉ P := by
  classical
  obtain ⟨x, hx, hxp⟩ := SetLike.not_le_iff_exists.mp h
  have hn : ∃ n, (DirectSum.decompose 𝒜 x n : A) ∉ P.toIdeal := by
    by_contra! hn
    exact hxp ((P.isHomogeneous.mem_iff 𝒜).mpr hn)
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, _, (DirectSum.decompose 𝒜 x n).property,
    I.isHomogeneous n hx, hn⟩

/-- An ideal contained in the irrelevant ideal has a positive-degree witness. -/
theorem exists_pos_homogeneous_mem_notMem (I P : HomogeneousIdeal 𝒜)
    (hI : I ≤ HomogeneousIdeal.irrelevant 𝒜) (h : ¬ I ≤ P) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧ x ∉ P := by
  obtain ⟨n, x, hxn, hxI, hxP⟩ := exists_homogeneous_mem_notMem 𝒜 I P h
  have hn : n ≠ 0 := by
    rintro rfl
    have hx0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp (hI hxI)
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxn] at hx0
    exact hxP (hx0.symm ▸ P.toIdeal.zero_mem)
  exact ⟨n, x, Nat.pos_of_ne_zero hn, hxn, hxI, hxP⟩

/-- A product supplies a homogeneous separator from any finite intersection.
The distinguished ideal supplies the positive degree. -/
theorem exists_pos_homogeneous_mem_all_notMem
    (I P : HomogeneousIdeal 𝒜) (hI : I ≤ HomogeneousIdeal.irrelevant 𝒜)
    (hP : P.toIdeal.IsPrime) (hIP : ¬ I ≤ P)
    (s : Finset (HomogeneousIdeal 𝒜)) (hs : ∀ Q ∈ s, ¬ Q ≤ P) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧
      (∀ Q ∈ s, x ∈ Q) ∧ x ∉ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨n, x, hn, hxn, hxI, hxP⟩ :=
        exists_pos_homogeneous_mem_notMem 𝒜 I P hI hIP
      exact ⟨n, x, hn, hxn, hxI, by simp, hxP⟩
  | @insert Q s hQs ih =>
      obtain ⟨n, x, hn, hxn, hxI, hxs, hxP⟩ :=
        ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ))
      obtain ⟨m, y, hym, hyQ, hyP⟩ :=
        exists_homogeneous_mem_notMem 𝒜 Q P (hs Q (Finset.mem_insert_self _ _))
      refine ⟨n + m, x * y, by omega, SetLike.mul_mem_graded hxn hym,
        I.toIdeal.mul_mem_right y hxI, ?_, hP.mul_notMem hxP hyP⟩
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact T.toIdeal.mul_mem_left x hyQ
      · exact T.toIdeal.mul_mem_right y (hxs T hT)

/-- Finite homogeneous prime avoidance. The positive-degree witness is
constructed without a hypothesis that any field is infinite. -/
theorem finite_homogeneous_prime_avoidance
    (I : HomogeneousIdeal 𝒜) (hI : I ≤ HomogeneousIdeal.irrelevant 𝒜)
    (s : Finset (HomogeneousIdeal 𝒜))
    (hprime : ∀ P ∈ s, P.toIdeal.IsPrime) (havoid : ∀ P ∈ s, ¬ I ≤ P) :
    ∃ (n : ℕ) (x : A), 0 < n ∧ x ∈ 𝒜 n ∧ x ∈ I ∧ ∀ P ∈ s, x ∉ P := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
      by_cases hcomp : ∃ P ∈ s, ∃ Q ∈ s, P ≠ Q ∧ P ≤ Q
      · obtain ⟨P, hPs, Q, hQs, hPQ, hle⟩ := hcomp
        obtain ⟨n, x, hn, hxn, hxI, hx⟩ := ih (s.erase P) (Finset.erase_ssubset hPs)
          (fun T hT => hprime T (Finset.mem_of_mem_erase hT))
          (fun T hT => havoid T (Finset.mem_of_mem_erase hT))
        refine ⟨n, x, hn, hxn, hxI, ?_⟩
        intro T hT hxT
        by_cases hTP : T = P
        · subst T
          exact hx Q (Finset.mem_erase.mpr ⟨Ne.symm hPQ, hQs⟩) (hle hxT)
        · exact hx T (Finset.mem_erase.mpr ⟨hTP, hT⟩) hxT
      · rcases s.eq_empty_or_nonempty with rfl | ⟨P, hPs⟩
        · exact ⟨1, 0, by omega, zero_mem _, I.toIdeal.zero_mem, by simp⟩
        · obtain ⟨n, x, hn, hxn, hxI, hx⟩ := ih (s.erase P) (Finset.erase_ssubset hPs)
            (fun T hT => hprime T (Finset.mem_of_mem_erase hT))
            (fun T hT => havoid T (Finset.mem_of_mem_erase hT))
          by_cases hxP : x ∈ P
          · have hsep : ∀ Q ∈ s.erase P, ¬ Q ≤ P := by
              intro Q hQ hQP
              exact hcomp ⟨Q, Finset.mem_of_mem_erase hQ, P, hPs,
                (Finset.mem_erase.mp hQ).1, hQP⟩
            obtain ⟨m, y, hm, hym, hyI, hys, hyP⟩ :=
              exists_pos_homogeneous_mem_all_notMem 𝒜 I P hI (hprime P hPs)
                (havoid P hPs) (s.erase P) hsep
            have hxm : x ^ m ∈ 𝒜 (n * m) := by
              simpa only [nsmul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded m hxn
            have hyn : y ^ n ∈ 𝒜 (n * m) := by
              simpa only [nsmul_eq_mul] using SetLike.pow_mem_graded n hym
            refine ⟨n * m, x ^ m + y ^ n, Nat.mul_pos hn hm, add_mem hxm hyn,
              I.toIdeal.add_mem (I.toIdeal.pow_mem_of_mem hxI m hm)
                (I.toIdeal.pow_mem_of_mem hyI n hn), ?_⟩
            intro Q hQ hsum
            by_cases hQP : Q = P
            · subst Q
              apply hyP
              exact (hprime P hPs).mem_of_pow_mem n
                ((P.toIdeal.add_mem_iff_right (P.toIdeal.pow_mem_of_mem hxP m hm)).mp hsum)
            · have hQerase := Finset.mem_erase.mpr ⟨hQP, hQ⟩
              apply hx Q hQerase
              exact (hprime Q hQ).mem_of_pow_mem m
                ((Q.toIdeal.add_mem_iff_left
                  (Q.toIdeal.pow_mem_of_mem (hys Q hQerase) n hn)).mp hsum)
          · refine ⟨n, x, hn, hxn, hxI, ?_⟩
            intro Q hQ
            by_cases hQP : Q = P
            · simpa only [hQP] using hxP
            · exact hx Q (Finset.mem_erase.mpr ⟨hQP, hQ⟩)

/-- Every finite subset of canonical `Proj` lies in one positive-degree
homogeneous basic affine open. In particular this includes finite fields. -/
theorem finite_subset_Proj_basicAffine (s : Finset (Proj 𝒜)) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧
      AlgebraicGeometry.IsAffineOpen (Proj.basicOpen 𝒜 f) ∧
      ∀ x ∈ s, x ∈ Proj.basicOpen 𝒜 f := by
  classical
  let t : Finset (HomogeneousIdeal 𝒜) := s.image (fun x => x.asHomogeneousIdeal)
  have hp : ∀ P ∈ t, P.toIdeal.IsPrime := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    exact x.isPrime
  have ha : ∀ P ∈ t, ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ P := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    exact x.not_irrelevant_le
  obtain ⟨n, f, hn, hf, _, havoid⟩ :=
    finite_homogeneous_prime_avoidance 𝒜 (HomogeneousIdeal.irrelevant 𝒜) le_rfl t hp ha
  refine ⟨n, f, hn, hf, Proj.isAffineOpen_basicOpen 𝒜 f hf hn, ?_⟩
  intro x hx
  exact havoid x.asHomogeneousIdeal (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Set-finite formulation of the canonical `Proj` affine-neighborhood lemma. -/
theorem finite_set_subset_Proj_basicAffine (s : Set (Proj 𝒜)) (hs : s.Finite) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧
      AlgebraicGeometry.IsAffineOpen (Proj.basicOpen 𝒜 f) ∧
      s ⊆ Proj.basicOpen 𝒜 f := by
  classical
  obtain ⟨n, f, hn, hf, haff, hs'⟩ := finite_subset_Proj_basicAffine 𝒜 hs.toFinset
  exact ⟨n, f, hn, hf, haff, fun x hx => hs' x (hs.mem_toFinset.mpr hx)⟩

end ArithCoh.SerreLambda
