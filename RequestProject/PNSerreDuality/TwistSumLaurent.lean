module

public import RequestProject.PNSerreDuality.TwistHomLaurent
public import RequestProject.TwistGeneration.FiniteTwistSums

/-!
# Morphisms between finite sums of twists are polynomial matrices

For finite sums of twisting sheaves (the terms of the S3B resolution), the actual sections over any
open decompose along the coproduct injections and the projections `twistSumπ`
(`twistSum_app_decomp`). Every morphism `F` between two finite twist sums has a matrix of Laurent
polynomials `twistSumMat F a' a` (Gate C entrywise), which computes `F` on Laurent coordinates on
every standard intersection (`Λ_twistSumMap`). If two composable morphisms compose to zero, the
product of their matrices is zero (`twistSumMat_mul_eq_zero`).
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset ArithCoh.Geom
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### Projections of a twist sum -/

section Proj

variable {A : Type} [DecidableEq A] (n : A → ℤ)

variable (R N) in
/-- The projection from a twist sum onto a summand. -/
def twistSumπ (a : A) : twistSum R N n ⟶ PNTwist R N (n a) :=
  twistSumDesc R N n fun b => if h : b = a then eqToHom (by rw [h]) else 0

@[reassoc] lemma twistSumι_π (b a : A) :
    twistSumι R N n b ≫ twistSumπ R N n a = if h : b = a then eqToHom (by rw [h]) else 0 :=
  twistSumι_desc R N n _ b

@[reassoc (attr := simp)] lemma twistSumι_π_self (a : A) :
    twistSumι R N n a ≫ twistSumπ R N n a = 𝟙 _ := by
  rw [twistSumι_π, dif_pos rfl, eqToHom_refl]

@[reassoc] lemma twistSumι_π_ne {b a : A} (h : b ≠ a) :
    twistSumι R N n b ≫ twistSumπ R N n a = 0 := by
  rw [twistSumι_π, dif_neg h]

/-- **The total identity** `∑ πₐ ≫ ιₐ = 𝟙`. -/
lemma twistSum_total [Fintype A] :
    ∑ a, twistSumπ R N n a ≫ twistSumι R N n a = 𝟙 (twistSum R N n) := by
  apply Sigma.hom_ext
  intro b
  change twistSumι R N n b ≫ _ = twistSumι R N n b ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id, sum_eq_single b]
  · rw [twistSumι_π_self_assoc]
  · intro a _ hab
    rw [twistSumι_π_ne_assoc n (Ne.symm hab), zero_comp]
  · intro h
    exact absurd (mem_univ b) h

end Proj

/-- Applying a finite sum of morphisms of modules to sections. -/
lemma modules_sum_app {M M' : (space R N).Modules} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ M'))
    (U : (space R N).Opens) (x : Γ(M, U)) :
    (∑ i ∈ s, f i).app U x = ∑ i ∈ s, (f i).app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Scheme.Modules.Hom.add_app]
    change (f a).app U x + (∑ i ∈ s, f i).app U x = _
    rw [ih]

lemma modules_comp_app {M M' M'' : (space R N).Modules} (f : M ⟶ M') (g : M' ⟶ M'')
    (U : (space R N).Opens) (x : Γ(M, U)) : (f ≫ g).app U x = g.app U (f.app U x) := rfl

section Decomp

variable {A : Type} [Fintype A] [DecidableEq A] (n : A → ℤ)

/-- **Sections of a twist sum decompose along the summands.** -/
lemma twistSum_app_decomp (U : (space R N).Opens) (x : Γ(twistSum R N n, U)) :
    x = ∑ a, (twistSumι R N n a).app U ((twistSumπ R N n a).app U x) := by
  have := congrArg (fun g => g.app U x) (twistSum_total (R := R) (N := N) n)
  simp only [modules_sum_app, modules_comp_app] at this
  rw [this]
  rfl

end Decomp

/-! ### Matrices -/

section Matrix

variable {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {n : A → ℤ} {n' : A' → ℤ}

variable (R N) in
/-- The entry `(a', a)` of a morphism of twist sums, as a morphism of twists. -/
def twistSumEntry (F : twistSum R N n ⟶ twistSum R N n') (a' : A') (a : A) :
    PNTwist R N (n a) ⟶ PNTwist R N (n' a') :=
  twistSumι R N n a ≫ F ≫ twistSumπ R N n' a'

variable (R N) in
/-- **The polynomial matrix** of a morphism of twist sums. -/
def twistSumMat (F : twistSum R N n ⟶ twistSum R N n') (a' : A') (a : A) : L (Fin (N + 1)) R :=
  chartSigma (twistSumEntry R N F a' a) 0

omit [Fintype A] [DecidableEq A] [Fintype A'] in
lemma twistSumMat_poly (hN : 0 < N) (F : twistSum R N n ⟶ twistSum R N n') (a' : A') (a : A) :
    ∀ α ∈ (twistSumMat R N F a' a).support, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = n' a' - n a :=
  twistHom_poly _ hN

omit [Fintype A'] in
/-- **A morphism of twist sums on Laurent coordinates.** -/
theorem Λ_twistSumMap (F : twistSum R N n ⟶ twistSum R N n') {I : Finset (Fin (N + 1))}
    (hI : I.Nonempty) (x : Γ(twistSum R N n, stdInter R N I)) (a' : A') :
    Λ (n' a') hI ((twistSumπ R N n' a').app _ (F.app _ x)) =
      ∑ a, toLaurentAlg (twistSumMat R N F a' a) *
        toLaurentAlg (Λ (n a) hI ((twistSumπ R N n a).app _ x)) := by
  conv_lhs => rw [twistSum_app_decomp n _ x]
  rw [map_sum, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  change Λ (n' a') hI ((twistSumEntry R N F a' a).app _ ((twistSumπ R N n a).app _ x)) = _
  rw [Λ_twistHom _ hI _ 0]
  rfl

/-- The exponent of `X_0^k`. -/
def e0 (k : ℤ) : Fin (N + 1) → ℤ := Pi.single 0 k

/-- The monomial `X_0^n` is a unit of the Laurent algebra. -/
lemma monomial0_mul_inv (k : ℤ) :
    AddMonoidAlgebra.single (e0 (N := N) k) (1 : R) *
      AddMonoidAlgebra.single (e0 (N := N) (-k)) (1 : R) = 1 := by
  unfold e0
  rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, add_neg_cancel,
    Pi.single_zero]
  rfl

/-- **Matrices of morphisms composing to zero multiply to zero.** -/
theorem twistSumMat_mul_eq_zero {A'' : Type} [Fintype A''] [DecidableEq A''] {n'' : A'' → ℤ}
    (F : twistSum R N n ⟶ twistSum R N n') (G : twistSum R N n' ⟶ twistSum R N n'')
    (hFG : F ≫ G = 0) (a'' : A'') (a : A) :
    ∑ a', toLaurentAlg (twistSumMat R N G a'' a') * toLaurentAlg (twistSumMat R N F a' a) = 0 := by
  -- a test section with monomial Laurent expansion in the summand `a`
  have hI : ({0} : Finset (Fin (N + 1))).Nonempty := singleton_nonempty 0
  have hadm : Adm (n a) {0} (Finsupp.single (e0 (N := N) (n a)) (1 : R)) := by
    intro β hβ
    have hβ' := mem_singleton.1 (Finsupp.support_single_subset hβ)
    subst hβ'
    refine ⟨by simp [e0], fun i hi => ?_⟩
    rw [mem_singleton]
    by_contra h
    have := mem_neg.1 hi
    simp [e0, h] at this
  obtain ⟨s, hs⟩ := (mem_range_Λ_iff (n a) hI _).2 hadm
  set t := (twistSumι R N n a).app _ s with ht
  have hπ : ∀ b, Λ (n b) hI ((twistSumπ R N n b).app _ t) =
      if b = a then Finsupp.single (e0 (N := N) (n a)) (1 : R) else 0 := by
    intro b
    rw [ht, ← modules_comp_app]
    by_cases hb : b = a
    · subst hb
      rw [twistSumι_π_self, if_pos rfl, ← hs]
      rfl
    · rw [twistSumι_π_ne n (Ne.symm hb), if_neg hb]
      change Λ (n b) hI 0 = 0
      exact map_zero _
  have hzero : Λ (n'' a'') hI ((twistSumπ R N n'' a'').app _ (G.app _ (F.app _ t))) = 0 := by
    rw [← modules_comp_app F G, hFG]
    change Λ (n'' a'') hI ((twistSumπ R N n'' a'').app _ 0) = 0
    rw [map_zero, map_zero]
  rw [Λ_twistSumMap G hI] at hzero
  simp_rw [Λ_twistSumMap F hI, hπ] at hzero
  have hsum : ∑ a', toLaurentAlg (twistSumMat R N G a'' a') *
      toLaurentAlg (∑ b, toLaurentAlg (twistSumMat R N F a' b) *
        toLaurentAlg (if b = a then Finsupp.single (e0 (N := N) (n a)) (1 : R)
          else 0)) =
      (∑ a', toLaurentAlg (twistSumMat R N G a'' a') * toLaurentAlg (twistSumMat R N F a' a)) *
        AddMonoidAlgebra.single (e0 (N := N) (n a)) (1 : R) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun a' _ => ?_
    rw [sum_eq_single a]
    · rw [if_pos rfl, mul_assoc]
      rfl
    · intro b _ hb
      rw [if_neg hb, toLaurentAlg_zero, mul_zero]
    · intro h
      exact absurd (mem_univ a) h
  rw [hsum] at hzero
  have := congrArg (· * AddMonoidAlgebra.single (e0 (N := N) (-(n a))) (1 : R)) hzero
  simp only [zero_mul] at this
  rwa [mul_assoc, monomial0_mul_inv, mul_one] at this

end Matrix

end ArithCoh.PNSerre
