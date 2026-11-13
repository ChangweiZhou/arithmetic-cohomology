import FaltingsHodgeAlmostAllIrreducible    -- `faltingsHodgeAlmostAllIrreducible_of_singular_finite`
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Deligne.Noether.FibreStalkBridge
import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields

/-! # Only finitely many fibres of `X → Spec 𝓞_K` are singular (N12-F)

For a `FaltingsModuliSurface X` (regular, smooth generic fibre):
**`faltingsSingularFibres_finite X`**:
`{v | (faltingsNoetherFibreSingularSet X.C₀ v).Nonempty}` is finite. Consequences:
* `faltingsHodgeAlmostAllIrreducible X` (discharges `FaltingsHodgeAlmostAllIrreducible` through
  `faltingsHodgeAlmostAllIrreducible_of_singular_finite`);
* `faltingsNoetherNodeCount_support_finite X` (the N12-F row: finitely many nodal places).

Proof (spreading out smoothness).
1. `sf_formallySmooth_of_generic`: points of `X` over the generic point lie in the smooth locus.
   `Spec K → Spec 𝓞_K` is a flat preimmersion (a localization), so is its base change
   `X_K → X`, whose stalk maps are therefore bijective (`sf_isIso_stalkMap`); smoothness of
   `X_K → Spec K` then transfers along the pullback square.
2. `sf_regular_fibre_of_formallySmooth`: at a closed point `x` of `X_v` lying in the smooth locus,
   the fibre stalk `𝒪_{X_v,x} = 𝒪_{X,x}/(ϖ)` (Deligne `fiber_stalk_bridge`) is regular:
   `𝒪_{X,x}` is regular (`X.regular`), `ϖ` is a nonzerodivisor (flatness), and `ϖ ∉ 𝔪_x²`
   by formal smoothness tested against `C = (𝒪_{B,v}/ϖ²)[T]/(f̃)`, `f̃` a monic lift of the
   minimal polynomial of a primitive element of the finite extension `κ(x)/κ(v)`
   (`sf_not_mem_sq_local`; `κ(x)` is finite by the Nullstellensatz, `sf_finite_residueField`).
   The cotangent-space algebra (`sf_regular_of_quotient` etc.) is ported from the Deligne
   session's `N12FinRegular`/`N12FinSmooth` (origin/codex/mumford-branch 51f8f88d3), renamed.
3. `faltingsSingularFibres_finite`: the non-smooth locus `Z` is closed, `X → Spec 𝓞_K` is
   proper so `f(Z)` is closed, it misses the generic point by 1, so `f(Z) = V(I)` with `I ≠ 0`,
   and by 2 every singular place `v` divides `I` (`Ideal.finite_factors`).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain IsLocalRing
open Polynomial
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Noether

namespace ArithCoh.Faltings.SingularFibres

/-! ### Local algebra -/

theorem sf_not_mem_sq_of_formallySmooth {R₀ S C : Type*} [CommRing R₀] [CommRing S]
    [CommRing C] [Algebra R₀ S] [Algebra R₀ C] [Algebra.FormallySmooth R₀ S]
    (I : Ideal S) (ϖ : R₀) (hsq : algebraMap R₀ C ϖ ^ 2 = 0) (hne : algebraMap R₀ C ϖ ≠ 0)
    (g : S →ₐ[R₀] C ⧸ Ideal.span {algebraMap R₀ C ϖ}) (hg : ∀ a ∈ I, g a = 0) :
    algebraMap R₀ S ϖ ∉ I ^ 2 := by
  have hJ2 : Ideal.span {algebraMap R₀ C ϖ} ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot]
  have hnil : IsNilpotent (Ideal.span {algebraMap R₀ C ϖ}) := ⟨2, by rw [hJ2]; rfl⟩
  let ψ : S →ₐ[R₀] C := Algebra.FormallySmooth.lift _ hnil g
  have hmem : ∀ a ∈ I, ψ a ∈ Ideal.span {algebraMap R₀ C ϖ} := by
    intro a ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, Algebra.FormallySmooth.mk_lift]
    exact hg a ha
  have hmap : Ideal.map (ψ : S →+* C) I ≤ Ideal.span {algebraMap R₀ C ϖ} :=
    Ideal.map_le_iff_le_comap.mpr hmem
  intro h
  have h2 : (ψ : S →+* C) (algebraMap R₀ S ϖ) ∈ Ideal.span {algebraMap R₀ C ϖ} ^ 2 := by
    have := Ideal.mem_map_of_mem (ψ : S →+* C) h
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmap 2 this
  rw [hJ2, Ideal.mem_bot] at h2
  apply hne
  rw [← h2]
  exact (ψ.commutes ϖ).symm

/-- **Test algebra.** Formally smooth local `R` over a local `R₀` with principal maximal ideal
`(t)`, `t ≠ 0`, and finite residue field of `R`: then `t ∉ 𝔪_R²`. -/
theorem sf_not_mem_sq_local {R₀ R : Type*} [CommRing R₀] [IsLocalRing R₀] [CommRing R]
    [IsLocalRing R] [Algebra R₀ R] [IsLocalHom (algebraMap R₀ R)] [Algebra.FormallySmooth R₀ R]
    [Finite (ResidueField R)] (t : R₀) (ht : maximalIdeal R₀ = Ideal.span {t}) (ht0 : t ≠ 0) :
    algebraMap R₀ R t ∉ maximalIdeal R ^ 2 := by
  classical
  haveI : Finite (ResidueField R₀) :=
    Finite.of_injective _ (algebraMap (ResidueField R₀) (ResidueField R)).injective
  haveI : FiniteDimensional (ResidueField R₀) (ResidueField R) := Module.Finite.of_finite
  let pb := Field.powerBasisOfFiniteOfSeparable (ResidueField R₀) (ResidueField R)
  have hint : IsIntegral (ResidueField R₀) pb.gen := IsIntegral.of_finite _ _
  set fbar := minpoly (ResidueField R₀) pb.gen with hfbar
  have hmon : fbar.Monic := minpoly.monic hint
  have hdeg : 0 < fbar.natDegree := minpoly.natDegree_pos hint
  have htm : t ∈ maximalIdeal R₀ := by rw [ht]; exact Ideal.mem_span_singleton_self t
  set I : Ideal R₀ := Ideal.span {t ^ 2} with hI
  have hIm : I ≤ maximalIdeal R₀ := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ htm 2 two_pos
  let π : R₀ ⧸ I →+* ResidueField R₀ := Ideal.Quotient.factor hIm
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hIm
  obtain ⟨ft, hft, hftdeg, hftmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := π) (p := fbar) ((Polynomial.mem_lifts _).mpr (Polynomial.map_surjective π hπ fbar)) hmon
  -- `t ∉ (t²)`
  have htI : t ∉ I := by
    intro h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    have hu : IsUnit (1 - c * t) := isUnit_one_sub_self_of_mem_nonunits _
      ((mem_maximalIdeal _).mp (Ideal.mul_mem_left _ c htm))
    apply ht0
    have h0 : t * (1 - c * t) = 0 := by linear_combination -hc
    exact (hu.mul_left_eq_zero).mp h0
  let C := AdjoinRoot ft
  have hCt : algebraMap R₀ C t = AdjoinRoot.mk ft (Polynomial.C (Ideal.Quotient.mk I t)) := by
    rw [IsScalarTower.algebraMap_apply R₀ (R₀ ⧸ I) C, AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C]
    rfl
  have hne : algebraMap R₀ C t ≠ 0 := by
    rw [hCt]
    intro h
    rw [AdjoinRoot.mk_eq_zero] at h
    refine hftmon.not_dvd_of_natDegree_lt ?_ ?_ h
    · rw [Ne, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]; exact htI
    · rw [Polynomial.natDegree_C, hftdeg]; exact hdeg
  have hsq : algebraMap R₀ C t ^ 2 = 0 := by
    rw [← map_pow, IsScalarTower.algebraMap_apply R₀ (R₀ ⧸ I) C,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero]
  set J : Ideal C := Ideal.span {algebraMap R₀ C t} with hJ
  let qD : C →+* C ⧸ J := Ideal.Quotient.mk J
  have hqt : algebraMap R₀ (C ⧸ J) t = 0 := by
    rw [IsScalarTower.algebraMap_apply R₀ C (C ⧸ J), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let i : ResidueField R₀ →+* C ⧸ J := Ideal.Quotient.lift (maximalIdeal R₀)
    (algebraMap R₀ (C ⧸ J)) (fun a ha => by
      rw [ht] at ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hqt, mul_zero])
  have hi : ∀ r : R₀, i (residue R₀ r) = algebraMap R₀ (C ⧸ J) r := fun r => rfl
  letI : Algebra (ResidueField R₀) (C ⧸ J) := i.toAlgebra
  let y : C ⧸ J := qD (AdjoinRoot.root ft)
  have hcomp : i.comp π = qD.comp (AdjoinRoot.of ft) := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    simp only [RingHom.comp_apply]
    change i (residue R₀ r) = qD (AdjoinRoot.of ft (algebraMap R₀ (R₀ ⧸ I) r))
    rw [hi, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R₀ C (C ⧸ J)]
    rfl
  have hy : Polynomial.aeval y fbar = 0 := by
    rw [Polynomial.aeval_def, ← hft, Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hcomp,
      ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  let h : ResidueField R →ₐ[ResidueField R₀] C ⧸ J := pb.lift y (by rw [← hfbar]; exact hy)
  let g : R →ₐ[R₀] C ⧸ J :=
    { (h : ResidueField R →+* C ⧸ J).comp (residue R) with
      commutes' := fun r => by
        change h (residue R (algebraMap R₀ R r)) = algebraMap R₀ (C ⧸ J) r
        rw [← ResidueField.map_residue, ← hi]
        exact h.commutes (residue R₀ r) }
  refine sf_not_mem_sq_of_formallySmooth (maximalIdeal R) t hsq hne g ?_
  intro a ha
  change h (residue R a) = 0
  rw [(residue_eq_zero_iff a).mpr ha, map_zero]

section Cot

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- `span_R s = ⊤` in `𝔪` iff the values generate `𝔪`. -/
theorem sf_span_top_iff (s : Set (maximalIdeal R)) :
    Submodule.span R s = ⊤ ↔ Ideal.span (Subtype.val '' s) = maximalIdeal R := by
  rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype
    (maximalIdeal R))).eq_iff, Submodule.map_span, Submodule.map_subtype_top]
  rfl

/-- `dim_κ 𝔪/𝔪² ≤ spanFinrank 𝔪`. -/
theorem sf_finrank_cotangent_le :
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
    rw [sf_span_top_iff, hval]; exact hspan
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
theorem sf_exists_gens_insert {ϖ : R} (hϖ : ϖ ∈ maximalIdeal R)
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
  rw [sf_span_top_iff, Set.image_insert_eq] at hspanR
  refine ⟨Subtype.val '' s', hs'fin.image _, ?_, hspanR⟩
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hs'card,
    Set.ncard_diff_singleton_add_one hwB hBfin, hcard]

end Cot


open scoped nonZeroDivisors in
/-- **Regular quotient.** `R` regular local Noetherian, `ϖ ∈ 𝔪` a nonzerodivisor with `ϖ ∉ 𝔪²`,
`f : R ↠ A` local with kernel `(ϖ)`: then `A` is regular (`spanFinrank 𝔪_A = dim A`). -/
theorem sf_regular_of_quotient {R A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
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
  obtain ⟨s, hsfin, hscard, hspan⟩ := sf_exists_gens_insert hϖ hsq
  have hfϖ : f ϖ = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self ϖ
  have hmA : maximalIdeal A = Ideal.span (f '' s) := by
    rw [← hmax, ← hspan, Ideal.map_span, Set.image_insert_eq, hfϖ, Ideal.span_insert_zero]
  have ha : (maximalIdeal A).spanFinrank ≤ s.ncard := by
    rw [hmA]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hsfin.image f)).trans
      (Set.ncard_image_le hsfin)
  have hd := sf_finrank_cotangent_le (R := R)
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
/-- **Smooth points have regular fibre stalks** (pure algebra). -/
theorem sf_regular_quotient_of_formallySmooth {R₀ R A : Type*} [CommRing R₀] [IsLocalRing R₀]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsLocalRing A]
    [Algebra R₀ R] [IsLocalHom (algebraMap R₀ R)] [Algebra.FormallySmooth R₀ R] [Module.Flat R₀ R]
    [Finite (ResidueField R)] (t : R₀) (ht : maximalIdeal R₀ = Ideal.span {t}) (ht0 : t ∈ R₀⁰)
    (ψ : R →+* A) (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ = Ideal.span {algebraMap R₀ R t})
    (hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) :
    ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A := by
  have htne : t ≠ 0 := nonZeroDivisors.ne_zero ht0
  have htm : t ∈ maximalIdeal R₀ := by rw [ht]; exact Ideal.mem_span_singleton_self t
  have hm : algebraMap R₀ R t ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (mem_maximalIdeal _).mp htm
  have hnzd : algebraMap R₀ R t ∈ R⁰ := by
    have hreg' : IsSMulRegular R t := Module.Flat.isSMulRegular_of_nonZeroDivisors ht0
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · apply hreg'
      show t • x = t • 0
      rw [Algebra.smul_def, smul_zero]; exact hx
    · apply hreg'
      show t • x = t • 0
      rw [Algebra.smul_def, smul_zero, mul_comm]; exact hx
  exact sf_regular_of_quotient ψ hψ hker hreg hm hnzd (sf_not_mem_sq_local t ht htne)


/-! ### Geometry -/

/-- A flat preimmersion has bijective stalk maps. -/
theorem sf_isIso_stalkMap {X Y : Scheme} (g : X ⟶ Y) [IsPreimmersion g] [Flat g] (x : X) :
    IsIso (g.stalkMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, g.stalkMap_surjective x⟩
  have hflat := Flat.stalkMap g x
  algebraize [(g.stalkMap x).hom]
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)

variable {K : Type} [Field K] [NumberField K]

/-- `X → Spec 𝓞_K` is locally of finite presentation (finite type over a Noetherian base). -/
theorem sf_locallyOfFinitePresentation (C : ProjectiveFlatRelativeCurve K) :
    LocallyOfFinitePresentation C.f := by
  haveI := C.proper
  refine HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation).mpr fun U V e => ?_
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType C.f inferInstance U V e
  haveI : IsNoetherianRing Γ(Spec (CommRingCat.of (𝓞 K)), U) :=
    IsLocallyNoetherian.component_noetherian U
  exact RingHom.FinitePresentation.of_finiteType.mp h

instance sf_genericBaseMap_isPreimmersion : IsPreimmersion (genericBaseMap K) :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K))

instance sf_genericBaseMap_flat : Flat (genericBaseMap K) := by
  unfold genericBaseMap
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors (𝓞 K)))

/-- **Points over the generic point are smooth points** of `X → Spec 𝓞_K`. -/
theorem sf_formallySmooth_of_generic (C : ProjectiveFlatRelativeCurve K)
    (hS : SmoothOfRelativeDimension 1 (genericFibreMap C)) (p : C.X)
    (hp : (C.f p).asIdeal = ⊥) : (C.f.stalkMap p).hom.FormallySmooth := by
  haveI : Smooth (genericFibreMap C) := SmoothOfRelativeDimension.smooth 1 _
  -- `p` comes from the generic fibre
  obtain ⟨q, rfl⟩ : p ∈ Set.range (genericFibreι C) := by
    unfold genericFibreι
    erw [Scheme.Pullback.range_fst C.f (genericBaseMap K)]
    let pt : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨pt, ?_⟩
    unfold genericBaseMap
    rw [Spec.map_apply]
    apply PrimeSpectrum.ext
    rw [hp]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hι : IsIso ((genericFibreι C).stalkMap q) := by
    unfold genericFibreι; exact sf_isIso_stalkMap _ q
  have hj : ((genericBaseMap K).stalkMap (genericFibreMap C q)).hom.FormallySmooth := by
    haveI := sf_isIso_stalkMap (genericBaseMap K) (genericFibreMap C q)
    exact RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have hg : ((genericFibreMap C).stalkMap q).hom.FormallySmooth := by
    have h : q ∈ (genericFibreMap C).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    exact h
  have hcomp : ((genericFibreMap C ≫ genericBaseMap K).stalkMap q).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
    exact RingHom.FormallySmooth.stableUnderComposition _ _ hj hg
  have h2 : ((genericFibreι C ≫ C.f).stalkMap q).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (genericFibre_condition C) q]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mpr hcomp
  rw [Scheme.Hom.stalkMap_comp] at h2
  exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mp h2


/-- The maximal ideal of the stalk of `Spec 𝓞_K` at a closed point is generated by the germ of
any `ϖ ∈ v ∖ v²`. -/
theorem sf_baseStalk_maximal (y : Spec (CommRingCat.of (𝓞 K))) (hy : y.asIdeal.IsMaximal)
    (ϖ : 𝓞 K) (hϖ : ϖ ∈ y.asIdeal) (hϖ2 : ϖ ∉ y.asIdeal ^ 2) :
    maximalIdeal ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk y) =
      Ideal.span {(Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ)} := by
  have hU := isAffineOpen_top (Spec (CommRingCat.of (𝓞 K)))
  letI := TopCat.Presheaf.algebra_section_stalk (Spec (CommRingCat.of (𝓞 K))).presheaf
    (⟨y, trivial⟩ : (⊤ : (Spec (CommRingCat.of (𝓞 K))).Opens))
  haveI := hU.isLocalization_stalk ⟨y, trivial⟩
  set P := hU.primeIdealOf ⟨y, trivial⟩
  let e := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).commRingCatIsoToRingEquiv
  have hmem : ∀ s : Γ(Spec (CommRingCat.of (𝓞 K)), ⊤), s ∈ P.asIdeal ↔ (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom s ∈ y.asIdeal := by
    intro s
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk y) P.asIdeal s]
    change (Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ y trivial s ∈ maximalIdeal _ ↔ _
    rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine',
      PrimeSpectrum.mem_basicOpen, not_not]
  have hP : P.asIdeal = y.asIdeal.map (e.symm : 𝓞 K →+* Γ(Spec (CommRingCat.of (𝓞 K)), ⊤)) := by
    rw [Ideal.map_comap_of_equiv]
    ext s
    rw [hmem]
    rfl
  have hu : ∀ r : 𝓞 K, r ∉ y.asIdeal →
      IsUnit (((Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ y trivial).hom.comp (e.symm : 𝓞 K →+* Γ(Spec (CommRingCat.of (𝓞 K)), ⊤)) r) := by
    intro r hr
    rw [RingHom.comp_apply, ← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine',
      PrimeSpectrum.mem_basicOpen]
    change (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv r) ∉ y.asIdeal
    simpa using hr
  haveI := hy
  have hspan := ArithCoh.Deligne.Noether.map_maximal_eq_span_of_isUnit y.asIdeal _ hu ϖ hϖ hϖ2
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal, hP, Ideal.map_map]
  exact hspan

/-- Closed points of a closed fibre have finite residue fields (Nullstellensatz). -/
theorem sf_finite_residueField (C : ProjectiveFlatRelativeCurve K) (v : HeightOneSpectrum (𝓞 K))
    (x : C.f.fiber (faltingsNoetherBasePoint v)) (hx : IsClosed ({x} : Set _)) :
    Finite (ResidueField (C.X.presheaf.stalk (C.f.fiberι (faltingsNoetherBasePoint v) x))) := by
  haveI := C.proper
  haveI : LocallyOfFiniteType (C.f.fiberToSpecResidueField (faltingsNoetherBasePoint v)) := by
    unfold Scheme.Hom.fiberToSpecResidueField; infer_instance
  haveI : JacobsonSpace (C.f.fiber (faltingsNoetherBasePoint v)) :=
    LocallyOfFiniteType.jacobsonSpace (C.f.fiberToSpecResidueField (faltingsNoetherBasePoint v))
  haveI : LocallyOfFiniteType ((C.f.fiber (faltingsNoetherBasePoint v)).fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have hfin : IsFinite ((C.f.fiber (faltingsNoetherBasePoint v)).fromSpecResidueField x ≫ C.f.fiberToSpecResidueField (faltingsNoetherBasePoint v)) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    ((C.f.fiber (faltingsNoetherBasePoint v)).fromSpecResidueField x ≫ C.f.fiberToSpecResidueField (faltingsNoetherBasePoint v))
  have hφf : φ.hom.Finite := by rw [← IsFinite.SpecMap_iff, hφ]; exact hfin
  haveI : Finite ((Spec (CommRingCat.of (𝓞 K))).residueField (faltingsNoetherBasePoint v)) :=
    ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueFinite v
  algebraize [φ.hom]
  haveI h1 : Finite ((C.f.fiber (faltingsNoetherBasePoint v)).residueField x) :=
    Module.finite_of_finite ((Spec (CommRingCat.of (𝓞 K))).residueField (faltingsNoetherBasePoint v))
  haveI h2 : Finite (ResidueField ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x)) := h1
  exact Finite.of_injective (β := ResidueField ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x))
    (ResidueField.map ((C.f.fiberι (faltingsNoetherBasePoint v)).stalkMap x).hom)
    (ResidueField.map ((C.f.fiberι (faltingsNoetherBasePoint v)).stalkMap x).hom).injective

/-- **Smooth closed points of `X_v` are regular points of the fibre.** -/
theorem sf_regular_fibre_of_formallySmooth (C : ProjectiveFlatRelativeCurve K)
    (v : HeightOneSpectrum (𝓞 K)) (x : C.f.fiber (faltingsNoetherBasePoint v))
    (hx : IsClosed ({x} : Set _))
    (hreg : ((maximalIdeal (C.X.presheaf.stalk (C.f.fiberι _ x))).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk (C.f.fiberι _ x)))
    (hsm : (C.f.stalkMap (C.f.fiberι _ x)).hom.FormallySmooth) :
    ((maximalIdeal ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x)).spanFinrank :
      WithBot ℕ∞) = ringKrullDim ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x) := by
  haveI := C.proper
  haveI := C.flat
  haveI : IsLocallyNoetherian C.X := LocallyOfFiniteType.isLocallyNoetherian C.f
  have hmax : (faltingsNoetherBasePoint v).asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ϖ, hϖ, hϖ2⟩ : ∃ ϖ, ϖ ∈ v.asIdeal ∧ ϖ ∉ v.asIdeal ^ 2 := by
    have h := Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top
      (show 1 < 2 by norm_num)
    simp only [pow_one] at h
    obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt h
    exact ⟨a, ha, ha'⟩
  obtain ⟨hsurj, hker⟩ := ArithCoh.Deligne.Noether.fiber_stalk_bridge C.f (faltingsNoetherBasePoint v) hmax x ϖ hϖ hϖ2
  have hfs : C.f (C.f.fiberι (faltingsNoetherBasePoint v) x) = (faltingsNoetherBasePoint v) := (C.f.range_fiberι (faltingsNoetherBasePoint v)).subset ⟨x, rfl⟩
  have hmax' : (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)).asIdeal.IsMaximal := by rw [hfs]; exact hmax
  have hϖ' : ϖ ∈ (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)).asIdeal := by rw [hfs]; exact hϖ
  have hϖ2' : ϖ ∉ (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)).asIdeal ^ 2 := by rw [hfs]; exact hϖ2
  have ht := sf_baseStalk_maximal (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)) hmax' ϖ hϖ' hϖ2'
  have ht0 : (Spec (CommRingCat.of (𝓞 K))).presheaf.germ ⊤ (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ϖ) ∈ nonZeroDivisors _ := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have h1 := germ_injective_of_isIntegral (Spec (CommRingCat.of (𝓞 K)))
      (U := ⊤) (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)) trivial (h0.trans (map_zero _).symm)
    have hϖ0 : ϖ = 0 := by
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).hom h1
      simpa using this
    exact hϖ2 (hϖ0 ▸ Submodule.zero_mem _)
  haveI := sf_finite_residueField C v x hx
  have hflat := Flat.stalkMap C.f (C.f.fiberι (faltingsNoetherBasePoint v) x)
  algebraize [(C.f.stalkMap (C.f.fiberι (faltingsNoetherBasePoint v) x)).hom]
  haveI : IsLocalHom (algebraMap ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (C.f (C.f.fiberι (faltingsNoetherBasePoint v) x))) (C.X.presheaf.stalk (C.f.fiberι (faltingsNoetherBasePoint v) x))) :=
    inferInstanceAs (IsLocalHom (C.f.stalkMap (C.f.fiberι (faltingsNoetherBasePoint v) x)).hom)
  exact sf_regular_quotient_of_formallySmooth _ ht ht0 _ hsurj hker hreg

/-! ### Finiteness -/

/-- **Only finitely many fibres have a singular point**, for a regular projective flat curve
over `𝓞_K` with smooth generic fibre. -/
theorem sf_singular_finite (C : ProjectiveFlatRelativeCurve K)
    (hreg : ∀ y : C.X, ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
    (hS : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    {v : HeightOneSpectrum (𝓞 K) | (faltingsNoetherFibreSingularSet C v).Nonempty}.Finite := by
  haveI := C.proper
  haveI := sf_locallyOfFinitePresentation C
  set Z : Set C.X := (C.f.smoothLocus : Set C.X)ᶜ with hZdef
  have hZ : IsClosed Z := C.f.smoothLocus.isOpen.isClosed_compl
  have hSZ : IsClosed (C.f '' Z) := C.f.isClosedMap Z hZ
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hSZ
  have hI0 : I ≠ 0 := by
    rintro rfl
    have hη : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (CommRingCat.of (𝓞 K))) ∈ C.f '' Z := by
      rw [hI]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (by simp)
    obtain ⟨z, hz, hfz⟩ := hη
    exact hz (sf_formallySmooth_of_generic C hS z (by rw [hfz]))
  refine (Ideal.finite_factors hI0).subset ?_
  rintro v ⟨x, hxc, hxs⟩
  show v.asIdeal ∣ I
  rw [Ideal.dvd_iff_le]
  have hpZ : C.f.fiberι _ x ∈ Z := fun hm =>
    hxs (sf_regular_fibre_of_formallySmooth C v x hxc (hreg _) hm)
  have hmem : faltingsNoetherBasePoint v ∈ C.f '' Z :=
    ⟨_, hpZ, (C.f.range_fiberι _).subset ⟨x, rfl⟩⟩
  rw [hI] at hmem
  exact (PrimeSpectrum.mem_zeroLocus _ _).mp hmem

end ArithCoh.Faltings.SingularFibres

namespace ArithCoh.Faltings.HodgeIndex

open ArithCoh.Faltings ArithCoh.Faltings.SingularFibres

variable {K : Type} [Field K] [NumberField K]

/-- **N12-F: only finitely many fibres of `X → Spec 𝓞_K` have a singular point.** -/
theorem faltingsSingularFibres_finite (X : FaltingsModuliSurface K) :
    {v : HeightOneSpectrum (𝓞 K) | (faltingsNoetherFibreSingularSet X.C₀ v).Nonempty}.Finite :=
  sf_singular_finite X.C₀ X.regular X.smooth

/-- `FaltingsHodgeAlmostAllIrreducible` holds for every `FaltingsModuliSurface`. -/
theorem faltingsHodgeAlmostAllIrreducible (X : FaltingsModuliSurface K) :
    FaltingsHodgeAlmostAllIrreducible X :=
  faltingsHodgeAlmostAllIrreducible_of_singular_finite X (faltingsSingularFibres_finite X)

/-- **N12-F row**: finitely many nodal places, `{v | nodeCount_v ≠ 0}` is finite. -/
theorem faltingsNoetherNodeCount_support_finite (X : FaltingsModuliSurface K) :
    (Function.support fun v => faltingsNoetherNodeCount X.C₀ v).Finite := by
  refine (faltingsSingularFibres_finite X).subset fun v hv => ?_
  by_contra h
  apply hv
  have he : faltingsNoetherFibreSingularSet X.C₀ v = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  show faltingsNoetherNodeCount X.C₀ v = 0
  rw [faltingsNoetherNodeCount, he, finsum_mem_empty]

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.SingularFibres.sf_not_mem_sq_local
#print axioms ArithCoh.Faltings.SingularFibres.sf_regular_quotient_of_formallySmooth
#print axioms ArithCoh.Faltings.SingularFibres.sf_formallySmooth_of_generic
#print axioms ArithCoh.Faltings.SingularFibres.sf_regular_fibre_of_formallySmooth
#print axioms ArithCoh.Faltings.SingularFibres.sf_singular_finite
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsSingularFibres_finite
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsHodgeAlmostAllIrreducible
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsNoetherNodeCount_support_finite
