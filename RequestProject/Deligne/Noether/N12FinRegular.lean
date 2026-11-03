import RequestProject.Deligne.Noether.N12FinSmooth
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Finiteness of nodal places, local step 2: `ϖ ∉ 𝔪²` makes the fibre stalk regular

For a Noetherian local ring `R` (cotangent space `V = 𝔪/𝔪²`):
* `n12_finrank_cotangent_le`: `dim_κ V ≤ spanFinrank 𝔪`;
* `n12_exists_gens_insert`: if `ϖ ∉ 𝔪²`, then `𝔪 = (ϖ, x₁, …, x_{d−1})`, `d = dim_κ V`;
* `n12_regular_of_quotient`: if `R` is regular in the consumer's sense
  (`spanFinrank 𝔪 = dim R`), `ϖ ∈ 𝔪` is a nonzerodivisor with `ϖ ∉ 𝔪²`, and `R ↠ A` is local with
  kernel `(ϖ)`, then `A` is regular. (Applied to `𝒪_{X,x} ↠ 𝒪_{X_v,x}`, N13's stalk bridge.)
* `n12_regular_fibre_of_formallySmooth`: the same with `ϖ ∉ 𝔪²` supplied by formal smoothness
  and a test algebra (step 1).
-/

set_option autoImplicit false
noncomputable section
open IsLocalRing

namespace ArithCoh.Deligne.Noether

section Cot

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- `span_R s = ⊤` in `𝔪` iff the values generate `𝔪`. -/
theorem n12_span_top_iff (s : Set (maximalIdeal R)) :
    Submodule.span R s = ⊤ ↔ Ideal.span (Subtype.val '' s) = maximalIdeal R := by
  rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype
    (maximalIdeal R))).eq_iff, Submodule.map_span, Submodule.map_subtype_top]
  rfl

/-- `dim_κ 𝔪/𝔪² ≤ spanFinrank 𝔪`. -/
theorem n12_finrank_cotangent_le :
    Module.finrank (ResidueField R) (CotangentSpace R) ≤ (maximalIdeal R).spanFinrank := by
  obtain ⟨t, ht, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have htm : t ⊆ maximalIdeal R := fun x hx => hspan ▸ Submodule.subset_span hx
  have htfin : t.Finite := Set.finite_of_encard_eq_coe ht
  let t' : Set (maximalIdeal R) := Subtype.val ⁻¹' t
  have hval : Subtype.val '' t' = t := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, htm hx⟩, hx, rfl⟩
  have ht'span : Submodule.span R t' = ⊤ := by
    rw [n12_span_top_iff, hval]; exact hspan
  have hcot := (CotangentSpace.span_image_eq_top_iff (R := R)).mpr ht'span
  have ht'fin : t'.Finite := htfin.preimage Subtype.val_injective.injOn
  have himfin : ((maximalIdeal R).toCotangent '' t').Finite := ht'fin.image _
  haveI := himfin.fintype
  have h1 := finrank_span_le_card (R := ResidueField R) ((maximalIdeal R).toCotangent '' t')
  rw [hcot, finrank_top] at h1
  have h2 : ((maximalIdeal R).toCotangent '' t').toFinset.card ≤ t.ncard := by
    rw [← Set.ncard_eq_toFinset_card', ← hval, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_image_le ht'fin
  have h3 : (t.ncard : ℕ∞) = (maximalIdeal R).spanFinrank := by
    rw [htfin.cast_ncard_eq, ht]
  have h4 : t.ncard = (maximalIdeal R).spanFinrank := by exact_mod_cast h3
  exact (h1.trans h2).trans h4.le

/-- **Exchange with `ϖ`.** If `ϖ ∉ 𝔪²`, then `𝔪 = (ϖ, x₁, …, x_{d-1})` with `d = dim 𝔪/𝔪²`. -/
theorem n12_exists_gens_insert {ϖ : R} (hϖ : ϖ ∈ maximalIdeal R)
    (hsq : ϖ ∉ maximalIdeal R ^ 2) :
    ∃ s : Set R, s.Finite ∧ s.ncard + 1 = Module.finrank (ResidueField R) (CotangentSpace R) ∧
      Ideal.span (insert ϖ s) = maximalIdeal R := by
  let f := (maximalIdeal R).toCotangent
  let ϖm : maximalIdeal R := ⟨ϖ, hϖ⟩
  have hw : f ϖm ≠ 0 := fun h => hsq ((Ideal.toCotangent_eq_zero _ ϖm).mp h)
  have hli : LinearIndepOn (ResidueField R) id ({f ϖm} : Set (CotangentSpace R)) :=
    LinearIndepOn.singleton hw
  let B := hli.extend (Set.subset_univ _)
  have hwB : f ϖm ∈ B := hli.subset_extend (Set.subset_univ _) (Set.mem_singleton _)
  let b := Module.Basis.extend hli
  have hBfin : B.Finite := Set.toFinite B
  have hcard : B.ncard = Module.finrank (ResidueField R) (CotangentSpace R) := by
    rw [Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]
  obtain ⟨s', hs'sub, hbij⟩ := Set.exists_subset_bijOn (f ⁻¹' (B \ {f ϖm})) f
  have himg : f '' (f ⁻¹' (B \ {f ϖm})) = B \ {f ϖm} :=
    Set.image_preimage_eq _ (maximalIdeal R).toCotangent_surjective
  rw [himg] at hbij
  have hs'fin : s'.Finite := Set.Finite.of_finite_image (hbij.image_eq ▸ hBfin.diff) hbij.injOn
  have hs'card : s'.ncard = (B \ {f ϖm}).ncard := by
    rw [← hbij.image_eq, hbij.injOn.ncard_image]
  have hspanV : Submodule.span (ResidueField R) (f '' insert ϖm s') = ⊤ := by
    rw [Set.image_insert_eq, hbij.image_eq, Set.insert_diff_singleton,
      Set.insert_eq_of_mem hwB]
    have := b.span_eq
    rwa [Module.Basis.range_extend] at this
  have hspanR := (CotangentSpace.span_image_eq_top_iff (R := R)).mp hspanV
  rw [n12_span_top_iff, Set.image_insert_eq] at hspanR
  refine ⟨Subtype.val '' s', hs'fin.image _, ?_, hspanR⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hs'card,
    Set.ncard_diff_singleton_add_one hwB hBfin, hcard]

end Cot


open scoped nonZeroDivisors in
/-- **Regular quotient.** `R` regular local Noetherian, `ϖ ∈ 𝔪` a nonzerodivisor with `ϖ ∉ 𝔪²`,
`f : R ↠ A` local with kernel `(ϖ)`: then `A` is regular (`spanFinrank 𝔪_A = dim A`). -/
theorem n12_regular_of_quotient {R A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [IsLocalRing A] (f : R →+* A) (hf : Function.Surjective f) {ϖ : R}
    (hker : RingHom.ker f = Ideal.span {ϖ})
    (hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R)
    (hϖ : ϖ ∈ maximalIdeal R) (hnzd : ϖ ∈ R⁰) (hsq : ϖ ∉ maximalIdeal R ^ 2) :
    ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A := by
  let e : R ⧸ Ideal.span {ϖ} ≃+* A :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have hdim : ringKrullDim A + 1 = ringKrullDim R := by
    rw [← ringKrullDim_eq_of_ringEquiv e]
    exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hnzd hϖ
  have hkerm : RingHom.ker f ≤ maximalIdeal R := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hϖ
  have hmax : Ideal.map f (maximalIdeal R) = maximalIdeal A := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf (maximalIdeal.isMaximal R) with h | h
    · exfalso
      have hc := Ideal.comap_map_of_surjective f hf (maximalIdeal R)
      rw [h, Ideal.comap_top] at hc
      have hk : Ideal.comap f ⊥ ≤ maximalIdeal R := by
        rw [← RingHom.ker_eq_comap_bot]; exact hkerm
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (hc ▸ sup_le le_rfl hk))
    · exact IsLocalRing.eq_maximalIdeal h
  obtain ⟨s, hsfin, hscard, hspan⟩ := n12_exists_gens_insert hϖ hsq
  have hfϖ : f ϖ = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self ϖ
  have hmA : maximalIdeal A = Ideal.span (f '' s) := by
    rw [← hmax, ← hspan, Ideal.map_span, Set.image_insert_eq, hfϖ, Ideal.span_insert_zero]
  have ha : (maximalIdeal A).spanFinrank ≤ s.ncard := by
    rw [hmA]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hsfin.image f)).trans
      (Set.ncard_image_le hsfin)
  have hd := n12_finrank_cotangent_le (R := R)
  haveI : IsNoetherianRing A := isNoetherianRing_of_surjective R A f hf
  have hle : ringKrullDim A ≤ ((maximalIdeal A).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank (maximalIdeal A) (Ideal.IsMaximal.ne_top inferInstance)
  have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ringKrullDim A = (k : WithBot ℕ∞) := by
    have hne : ringKrullDim A ≠ ⊥ := fun h => by rw [h] at hnn; exact absurd hnn (by decide)
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hne
    have hmt : m ≠ ⊤ := by
      rintro rfl
      rw [← hm] at hle
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤
          (((maximalIdeal A).spanFinrank : ℕ∞) : WithBot ℕ∞) := hle
      exact ENat.coe_ne_top _ (top_le_iff.mp (WithBot.coe_le_coe.mp h'))
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hmt
    exact ⟨k, hm.symm⟩
  rw [hk] at hle hdim ⊢
  rw [← hreg] at hdim
  have hdim' : k + 1 = (maximalIdeal R).spanFinrank := by exact_mod_cast hdim
  have hle' : k ≤ (maximalIdeal A).spanFinrank := by exact_mod_cast hle
  have : (maximalIdeal A).spanFinrank = k := by omega
  rw [this]

open scoped nonZeroDivisors in
/-- **Smooth points have regular fibre stalks** (given a test algebra `C` for step 1). -/
theorem n12_regular_fibre_of_formallySmooth {R₀ R A C : Type*} [CommRing R₀] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsLocalRing A] [CommRing C]
    [Algebra R₀ R] [Algebra R₀ C] [Algebra.FormallySmooth R₀ R] (f : R →+* A)
    (hf : Function.Surjective f) {ϖ : R₀} (hker : RingHom.ker f = Ideal.span {algebraMap R₀ R ϖ})
    (hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R)
    (hϖ : algebraMap R₀ R ϖ ∈ maximalIdeal R) (hnzd : algebraMap R₀ R ϖ ∈ R⁰)
    (hsq : algebraMap R₀ C ϖ ^ 2 = 0) (hne : algebraMap R₀ C ϖ ≠ 0)
    (g : R →ₐ[R₀] C ⧸ Ideal.span {algebraMap R₀ C ϖ}) (hg : ∀ a ∈ maximalIdeal R, g a = 0) :
    ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
  n12_regular_of_quotient f hf hker hreg hϖ hnzd
    (n12_not_mem_sq_of_formallySmooth (maximalIdeal R) ϖ hsq hne g hg)

end ArithCoh.Deligne.Noether
