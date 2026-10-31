import RequestProject.Deligne.FRR.ZKCountMem
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Row Z15 `hdual` (R4)(G2), algebra: the order of a Dedekind domain at a place is the order of the local DVR (worker wF1)

Pure algebra. `B` Dedekind, `F = Frac B`, `v ∈ HeightOneSpectrum B`, `zdOrd v z = count_v (z)`.
* `zdOrd_mul`, `zdOrd_zpow`, `zdOrd_algebraMap_nonneg`, `zd_mem_of_ord_nonneg`, `zdOrd_algebraMap_eq_zero` (`s ∉ v`),
  `zd_exists_ord_one` (an element of order one);
* **`zd_ord_nonneg_iff`**: for `z ≠ 0`, `ord_v z ≥ 0 ↔ z·s ∈ B` for some `s ∉ v` (`B_v = {ord_v ≥ 0}`);
* **`zd_ord_eq_of_dvr`**: if a DVR `O ⊆ F` has `O ∖ 0 = {ord_v ≥ 0}`, every presentation `z = u ϖᵏ` (`u ∈ Oˣ`,
  `ϖ` irreducible) has `ord_v z = k` (FRR's `frrCanonicalOrdAt` is defined by such a presentation).
-/

noncomputable section
set_option autoImplicit false
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

section Ord
variable {B F : Type*} [CommRing B] [IsDedekindDomain B] [Field F] [Algebra B F] [IsFractionRing B F]
  (v : HeightOneSpectrum B)

theorem zdOrd_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : zdOrd v (a * b) = zdOrd v a + zdOrd v b := by
  rw [zdOrd, ← spanSingleton_mul_spanSingleton, count_mul F v (spanSingleton_ne_zero_iff.mpr ha)
    (spanSingleton_ne_zero_iff.mpr hb)]

theorem zdOrd_zpow (a : F) (k : ℤ) : zdOrd v (a ^ k) = k * zdOrd v a := by
  have h : spanSingleton B⁰ (a ^ k) = spanSingleton B⁰ a ^ k := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, zpow_natCast, spanSingleton_pow]
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, spanSingleton_pow, spanSingleton_inv]
  rw [zdOrd, h, count_zpow]

theorem zdOrd_algebraMap_nonneg (b : B) : 0 ≤ zdOrd v (algebraMap B F b) := by
  rw [zdOrd, ← coeIdeal_span_singleton]; exact count_coe_nonneg F v _

/-- A nonzero `z ∈ F` with `ord_w z ≥ 0` for all `w` lies in `B`. -/
theorem zd_mem_of_ord_nonneg {z : F} (hz : z ≠ 0) (h : ∀ w : HeightOneSpectrum B, 0 ≤ zdOrd w z) :
    ∃ b : B, algebraMap B F b = z :=
  (mem_one_iff B⁰).mp ((zd_mem_iff_count (one_ne_zero (α := FractionalIdeal B⁰ F)) hz).mpr fun w => by rw [count_one]; exact h w)

theorem zdOrd_algebraMap_eq_zero {s : B} (hs : s ∉ v.asIdeal) : zdOrd v (algebraMap B F s) = 0 := by
  have hs0 : algebraMap B F s ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      fun h => hs (h ▸ v.asIdeal.zero_mem)))
  refine le_antisymm ?_ (zdOrd_algebraMap_nonneg v s)
  by_contra hlt
  push_neg at hlt
  have hmem : algebraMap B F s ∈ (v.asIdeal : FractionalIdeal B⁰ F) := by
    refine (zd_mem_iff_count (coeIdeal_ne_zero.mpr v.ne_bot) hs0).mpr fun w => ?_
    classical
    rw [count_maximal]
    split_ifs with h
    · subst h; omega
    · exact zdOrd_algebraMap_nonneg w s
  obtain ⟨s', hs', he⟩ := (mem_coeIdeal _).mp hmem
  exact hs (IsFractionRing.injective B F he ▸ hs')

/-- An element of order one at `v`. -/
theorem zd_exists_ord_one : ∃ t : F, t ≠ 0 ∧ zdOrd v t = 1 := by
  set P : FractionalIdeal B⁰ F := (v.asIdeal : FractionalIdeal B⁰ F)
  have hP : P ≠ 0 := coeIdeal_ne_zero.mpr v.ne_bot
  have hle : P ^ 2 ≤ P := by
    rw [pow_two]; exact (mul_le_mul_right coeIdeal_le_one P).trans_eq (mul_one P)
  have hne : P ^ 2 ≠ P := fun h => by
    have := congrArg (count F v) h
    rw [count_pow, count_self] at this; norm_num at this
  obtain ⟨t, htP, ht2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  have ht0 : t ≠ 0 := fun h => ht2 (h ▸ zero_mem _)
  refine ⟨t, ht0, ?_⟩
  have h1 := (zd_mem_iff_count hP ht0).mp htP
  have h2 := mt (zd_mem_iff_count (pow_ne_zero 2 hP) ht0).mpr ht2
  push_neg at h2
  obtain ⟨w, hw⟩ := h2
  classical
  rw [count_pow] at hw
  have h1w := h1 w
  have h1v := h1 v
  rw [count_maximal] at h1w hw
  rw [count_self] at h1v
  split_ifs at h1w hw with h
  · subst h; omega
  · omega

/-- **The local ring at `v` by orders**: `ord_v z ≥ 0 ↔ z = b/s` with `s ∉ v`. -/
theorem zd_ord_nonneg_iff {z : F} (hz : z ≠ 0) :
    0 ≤ zdOrd v z ↔ ∃ b s : B, s ∉ v.asIdeal ∧ z * algebraMap B F s = algebraMap B F b := by
  constructor
  · intro hv
    obtain ⟨a, c, hc, hac⟩ := IsFractionRing.div_surjective (A := B) z
    have hc0 : algebraMap B F c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
    have hza : z * algebraMap B F c = algebraMap B F a := by rw [← hac, div_mul_cancel₀ _ hc0]
    have ha0 : algebraMap B F a ≠ 0 := hza ▸ mul_ne_zero hz hc0
    set P : FractionalIdeal B⁰ F := (v.asIdeal : FractionalIdeal B⁰ F)
    have hP : P ≠ 0 := coeIdeal_ne_zero.mpr v.ne_bot
    set N : FractionalIdeal B⁰ F := spanSingleton B⁰ (algebraMap B F c) * P ^ (-zdOrd v (algebraMap B F c))
    have hN0 : N ≠ 0 := mul_ne_zero (spanSingleton_ne_zero_iff.mpr hc0) (zpow_ne_zero _ hP)
    classical
    have hcN : ∀ w, count F w N = zdOrd w (algebraMap B F c) -
        (if v = w then zdOrd v (algebraMap B F c) else 0) := fun w => by
      rw [count_mul F w (spanSingleton_ne_zero_iff.mpr hc0) (zpow_ne_zero _ hP), count_zpow, count_maximal]
      split_ifs <;> simp only [zdOrd] <;> ring
    have hNnn : ∀ w, 0 ≤ count F w N := fun w => by
      rw [hcN]; split_ifs with h
      · subst h; simp
      · simpa using zdOrd_algebraMap_nonneg w c
    have hN1 : N ≤ 1 := zd_le_one_of_count_nonneg hN0 hNnn
    have hNP : ¬ N ≤ P := fun h => by
      have := count_mono F v hN0 h
      rw [count_self, hcN, if_pos rfl, sub_self] at this; omega
    obtain ⟨t, htN, htP⟩ := Set.not_subset.mp hNP
    obtain ⟨s, rfl⟩ := (mem_one_iff B⁰).mp (hN1 htN)
    have hsv : s ∉ v.asIdeal := fun h => htP (mem_coeIdeal_of_mem _ h)
    have ht0 : algebraMap B F s ≠ 0 := fun h => htP (h ▸ zero_mem _)
    have hts := (zd_mem_iff_count hN0 ht0).mp htN
    obtain ⟨b, hb⟩ := zd_mem_of_ord_nonneg (B := B) (mul_ne_zero hz ht0) fun w => by
      rw [zdOrd_mul w hz ht0]
      have h1 := hts w
      rw [hcN] at h1
      split_ifs at h1 with h
      · subst h; have := zdOrd_algebraMap_nonneg (F := F) v s; omega
      · have h2 := congrArg (zdOrd w) hza
        rw [zdOrd_mul w hz hc0] at h2
        have := zdOrd_algebraMap_nonneg (F := F) w a
        omega
    exact ⟨b, s, hsv, hb.symm⟩
  · rintro ⟨b, s, hs, h⟩
    have hs0 : algebraMap B F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ v.asIdeal.zero_mem))
    have := congrArg (zdOrd v) h
    rw [zdOrd_mul v hz hs0, zdOrd_algebraMap_eq_zero v hs, add_zero] at this
    rw [this]; exact zdOrd_algebraMap_nonneg v b

/-- **(G2) The order of a DVR `O ⊆ F` with `O ∖ 0 = {ord_v ≥ 0}` is `ord_v`**: any presentation
`z = u ϖᵏ` (`u ∈ Oˣ`, `ϖ` irreducible) has `ord_v z = k`. -/
theorem zd_ord_eq_of_dvr {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
    (hinj : Function.Injective (algebraMap O F))
    (hO : ∀ z : F, z ≠ 0 → ((∃ c : O, algebraMap O F c = z) ↔ 0 ≤ zdOrd v z))
    (u : Oˣ) {ϖ : O} (hϖ : Irreducible ϖ) (k : ℤ) {z : F}
    (hz : z = algebraMap O F u * algebraMap O F ϖ ^ k) : zdOrd v z = k := by
  have hne : ∀ c : O, c ≠ 0 → algebraMap O F c ≠ 0 := fun c hc h =>
    hc (hinj (h.trans (map_zero _).symm))
  have hu0 := hne _ u.ne_zero
  have hϖ0 := hne _ hϖ.ne_zero
  have hu : zdOrd v (algebraMap O F u) = 0 := by
    have h1 := (hO _ hu0).mp ⟨_, rfl⟩
    have h2 := (hO _ (inv_ne_zero hu0)).mp ⟨(u⁻¹ : Oˣ), by rw [map_units_inv]⟩
    have h3 := zdOrd_mul v hu0 (inv_ne_zero hu0)
    rw [mul_inv_cancel₀ hu0, zdOrd, spanSingleton_one, count_one] at h3
    omega
  have hϖ1 : 1 ≤ zdOrd v (algebraMap O F ϖ) := by
    have h1 := (hO _ hϖ0).mp ⟨_, rfl⟩
    by_contra h
    have h3 := zdOrd_mul v hϖ0 (inv_ne_zero hϖ0)
    rw [mul_inv_cancel₀ hϖ0, zdOrd, spanSingleton_one, count_one] at h3
    obtain ⟨c, hc⟩ := (hO _ (inv_ne_zero hϖ0)).mpr (by omega)
    refine hϖ.not_isUnit (IsUnit.of_mul_eq_one c (hinj ?_))
    rw [map_mul, hc, mul_inv_cancel₀ hϖ0, map_one]
  have hϖ2 : zdOrd v (algebraMap O F ϖ) ≤ 1 := by
    obtain ⟨t, ht0, ht⟩ := zd_exists_ord_one v (F := F)
    obtain ⟨c, rfl⟩ := (hO t ht0).mpr (by omega)
    have hc : c ∈ IsLocalRing.maximalIdeal O := fun hcu => by
      have h2 := (hO _ (inv_ne_zero ht0)).mp ⟨(hcu.unit⁻¹ : Oˣ), by rw [map_units_inv]; rfl⟩
      have h3 := zdOrd_mul v ht0 (inv_ne_zero ht0)
      rw [mul_inv_cancel₀ ht0, zdOrd, spanSingleton_one, count_one] at h3
      omega
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton] at hc
    obtain ⟨d, rfl⟩ := hc
    have hd0 : d ≠ 0 := fun h => ht0 (by rw [h, mul_zero, map_zero])
    rw [map_mul, zdOrd_mul v hϖ0 (hne d hd0)] at ht
    have := (hO _ (hne d hd0)).mp ⟨d, rfl⟩
    omega
  rw [hz, zdOrd_mul v hu0 (zpow_ne_zero _ hϖ0), zdOrd_zpow, hu]
  have : zdOrd v (algebraMap O F ϖ) = 1 := le_antisymm hϖ2 hϖ1
  rw [this]; ring

end Ord

end ArithCoh.Deligne.FRR
