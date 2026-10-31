import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Local intersection lengths and `log #` (FRR row A05, finite part)

FRR's finite local term is `Σ_x ℓ_{𝒪_{X,x}}(𝒪_{X,x}/(I + J)) · log #κ(x)`
(`actualRRDistinctPrimeFiniteIntersection`). On a chart ring `R` this file proves:
* `localLength_eq_add`: `ℓ_{R_m}` is additive in short exact sequences, since localization is exact.
* `localLength_simple_self`, `localLength_simple_of_ne`: a simple `S` has `ℓ_{R_m}(S_m) = 1` at
  `m = ann S` and `0` elsewhere.
* **`log_card_eq_sum_localLength`**: for a finite `R`-module `N` of finite length and a finite set
  `s` of maximal ideals containing its support,
  `log #N = Σ_{m ∈ s} ℓ_{R_m}(N_m) · log #(R/m)`.

With `N = R/(I + J)` the right side is the local intersection sum, so it equals `log #(R/(I + J))`.
This is what makes `card_tensor_ringOfIntegers_eq_pow` apply (`LocalLengthBaseChange.lean`).
-/

open Module

namespace ArithCoh.Deligne.FRR

variable {R : Type*} [CommRing R]

/-- `ℓ_{R_m}(N_m)`. -/
noncomputable def localLength (m : Ideal R) [m.IsPrime] (N : Type*) [AddCommGroup N] [Module R N] :
    ℕ∞ :=
  Module.length (Localization.AtPrime m) (LocalizedModule m.primeCompl N)

/-- Localization is exact, so `ℓ_{R_m}` is additive along `0 → N' → M → M/N' → 0`. -/
theorem localLength_eq_add (m : Ideal R) [m.IsPrime] {M : Type*} [AddCommGroup M] [Module R M]
    (N' : Submodule R M) :
    localLength m M = localLength m N' + localLength m (M ⧸ N') := by
  let S := m.primeCompl
  let f := (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S N')
      (LocalizedModule.mkLinearMap S M) N'.subtype).extendScalarsOfIsLocalization S
      (Localization.AtPrime m)
  let g := (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S (M ⧸ N')) N'.mkQ).extendScalarsOfIsLocalization S
      (Localization.AtPrime m)
  exact Module.length_eq_add_of_exact f g
    (IsLocalizedModule.map_injective S _ _ _ N'.injective_subtype)
    (IsLocalizedModule.map_surjective S _ _ _ N'.mkQ_surjective)
    (LocalizedModule.map_exact S _ _ (LinearMap.exact_subtype_mkQ N'))

variable {S : Type*} [AddCommGroup S] [Module R S]

/-- A simple module localizes to zero away from its annihilator. -/
theorem localLength_simple_of_ne [IsSimpleModule R S] (m : Ideal R) [m.IsMaximal]
    (h : Module.annihilator R S ≠ m) : localLength m S = 0 := by
  have hmax : (Module.annihilator R S).IsMaximal := IsSimpleModule.annihilator_isMaximal
  have hnle : ¬ Module.annihilator R S ≤ m := fun hle =>
    h (hmax.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hle)
  obtain ⟨r, hr, hrm⟩ := Set.not_subset.mp hnle
  rw [localLength, Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro x
  exact ⟨r, hrm, Module.mem_annihilator.mp hr x⟩

/-- A simple module localizes to a simple module at its annihilator. -/
theorem localLength_simple_self [IsSimpleModule R S] (m : Ideal R) [m.IsMaximal]
    (h : Module.annihilator R S = m) : localLength m S = 1 := by
  have hx : ∀ x : S, x ≠ 0 → ∀ u ∈ m.primeCompl, u • x ≠ 0 := by
    intro x hx0 u hu hux
    have hle : Module.annihilator R S ≤ LinearMap.ker (LinearMap.toSpanSingleton R S x) :=
      fun r hr => by simpa using Module.mem_annihilator.mp hr x
    have hmaxx := IsSimpleModule.ker_toSpanSingleton_isMaximal R hx0
    have heq := (h ▸ (inferInstance : m.IsMaximal)).eq_of_le hmaxx.ne_top hle
    exact hu (h ▸ heq ▸ (by simpa using hux))
  suffices hs : IsSimpleModule (Localization.AtPrime m) (LocalizedModule m.primeCompl S) by
    rw [localLength]; exact Module.length_eq_one _ _
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  haveI : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨x0, hx0⟩ := exists_ne (0 : S)
  refine ⟨⟨LocalizedModule.mk x0 1, 0, fun he => ?_⟩, fun z hz w => ?_⟩
  · rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at he
    obtain ⟨u, hu⟩ := he
    simp only [one_smul, smul_zero] at hu
    exact hx x0 hx0 u u.2 hu
  · induction z using LocalizedModule.induction_on with
    | h x t =>
    induction w using LocalizedModule.induction_on with
    | h y v =>
    have hx0' : x ≠ 0 := by rintro rfl; exact hz (LocalizedModule.zero_mk t)
    obtain ⟨r, rfl⟩ := ((isSimpleModule_iff_toSpanSingleton_surjective (R := R) (M := S)).mp inferInstance).2 x hx0' y
    refine ⟨Localization.mk (r * t) v, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, mul_smul]
    rw [← LocalizedModule.mk_cancel_common_right v t, Submonoid.smul_def, smul_comm]


/-- A simple module has `ℓ_{R_m}(S_m) ≤ 1`. -/
theorem localLength_simple_le_one [IsSimpleModule R S] (m : Ideal R) [m.IsMaximal] :
    localLength m S ≤ 1 := by
  by_cases h : Module.annihilator R S = m
  · rw [localLength_simple_self m h]
  · rw [localLength_simple_of_ne m h]; exact zero_le _

theorem localLength_ne_top (m : Ideal R) [m.IsMaximal] : ∀ (N : Type*) [AddCommGroup N]
    [Module R N], IsFiniteLength R N → localLength m N ≠ ⊤ := by
  intro N _ _ hN
  induction hN with
  | of_subsingleton =>
    rw [localLength, Module.length_eq_zero_iff.mpr inferInstance]; exact ENat.zero_ne_top
  | @of_simple_quotient M _ _ N' _ _ ih =>
    rw [localLength_eq_add m N']
    exact WithTop.add_ne_top.mpr ⟨ih, ne_top_of_le_ne_top ENat.one_ne_top
      (localLength_simple_le_one m)⟩

/-- `S ≅ R / ann S` for a simple `S`, so `#S = #(R / ann S)`. -/
theorem card_simple_eq [IsSimpleModule R S] :
    Nat.card S = Nat.card (R ⧸ Module.annihilator R S) := by
  obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R S)
  rw [e.annihilator_eq, Ideal.annihilator_quotient]
  exact Nat.card_congr e.toEquiv

open scoped Classical in
universe u in
/-- **Local lengths and cardinality.** For a finite `R`-module `N` of finite length and a finite
set `s` of maximal ideals containing its support:
`log #N = Σ_{m ∈ s} ℓ_{R_m}(N_m) · log #(R/m)`. -/
theorem log_card_eq_sum_localLength (s : Finset (MaximalSpectrum R)) :
    ∀ (N : Type u) [AddCommGroup N] [Module R N], IsFiniteLength R N → ∀ [Finite N],
      (∀ m ∉ s, localLength m.asIdeal N = 0) →
      Real.log (Nat.card N : ℝ) = ∑ m ∈ s,
        ((localLength m.asIdeal N).toNat : ℝ) * Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ) := by
  intro N _ _ hN
  induction hN with
  | @of_subsingleton M _ _ _ =>
    intro _ _
    have h0 : ∀ m : MaximalSpectrum R, localLength m.asIdeal M = 0 := fun m => by
      rw [localLength, Module.length_eq_zero_iff]; infer_instance
    simp [h0, Nat.card_unique]
  | @of_simple_quotient M _ _ N' _ _ ih =>
    intro _ hs
    haveI : Finite (M ⧸ N') := Finite.of_surjective N'.mkQ (Submodule.mkQ_surjective N')
    have hadd := fun m : MaximalSpectrum R => localLength_eq_add m.asIdeal N'
    have hN's : ∀ m ∉ s, localLength m.asIdeal N' = 0 := fun m hm => by
      have := hs m hm; rw [hadd m] at this; exact (add_eq_zero.mp this).1
    have hmax : (Module.annihilator R (M ⧸ N')).IsMaximal := IsSimpleModule.annihilator_isMaximal
    let m0 : MaximalSpectrum R := ⟨_, hmax⟩
    have hS : ∀ m : MaximalSpectrum R, localLength m.asIdeal (M ⧸ N') = if m = m0 then 1 else 0 := by
      intro m
      split_ifs with h
      · subst h; exact localLength_simple_self _ rfl
      · refine localLength_simple_of_ne _ fun h' => h ?_
        exact MaximalSpectrum.ext h'.symm
    have hm0 : m0 ∈ s := by
      by_contra hc
      have := hs m0 hc
      rw [hadd m0, hS m0, if_pos rfl] at this
      exact one_ne_zero (add_eq_zero.mp this).2
    have hfin : ∀ m : MaximalSpectrum R, localLength m.asIdeal N' ≠ ⊤ := fun m =>
      localLength_ne_top m.asIdeal N' ‹_›
    have hsum : ∑ m ∈ s, ((localLength m.asIdeal M).toNat : ℝ) *
        Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ) =
        (∑ m ∈ s, ((localLength m.asIdeal N').toNat : ℝ) *
          Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ)) +
        Real.log (Nat.card (R ⧸ m0.asIdeal) : ℝ) := by
      rw [← Finset.add_sum_erase s _ hm0, ← Finset.add_sum_erase s _ hm0]
      have hrest : ∀ m ∈ s.erase m0, ((localLength m.asIdeal M).toNat : ℝ) *
          Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ) = ((localLength m.asIdeal N').toNat : ℝ) *
          Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ) := fun m hm => by
        rw [hadd m, hS m, if_neg (Finset.ne_of_mem_erase hm), add_zero]
      rw [Finset.sum_congr rfl hrest, hadd m0, hS m0, if_pos rfl,
        ENat.toNat_add (hfin m0) ENat.one_ne_top]
      simp only [ENat.toNat_one, Nat.cast_add, Nat.cast_one]
      ring
    have hcard := Submodule.card_eq_card_quotient_mul_card N'
    have hc1 : (Nat.card N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hc2 : (Nat.card (M ⧸ N') : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hsum, ← ih hN's, hcard, Nat.cast_mul, Real.log_mul hc1 hc2, card_simple_eq (R := R) (S := M ⧸ N')]

end ArithCoh.Deligne.FRR
