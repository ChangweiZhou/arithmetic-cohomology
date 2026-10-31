import RequestProject.Deligne.Noether.LocalLengthTransfer
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Algebra.Module.SpanRank
import Mathlib.Tactic.LinearCombination

/-! # The associated graded ring of a 2-dimensional regular local ring (N13 / semistability)

For a Noetherian local domain `A` with `𝔪 = (x,y)` and `dim A = 2`:

* `quot_cancel_of_regular2`: `A/(x)` is a domain in which `ȳ ≠ 0` (via
  `isDomain_of_maximalIdeal_span_singleton`: a Noetherian local ring of dimension `≥ 1` with
  principal maximal ideal is a domain; dimension drop by Krull's height theorem);
* `exists_form_of_mem_pow`: `𝔪^d` is spanned by `xⁱy^{d-i}`;
* `mem_pow_of_mul_mem_pow_succ`: `x·w ∈ 𝔪^{n+1} ⇒ w ∈ 𝔪^n`;
* `coeff_mem_of_form_mem_pow_succ`: `Σ aᵢxⁱy^{d-i} ∈ 𝔪^{d+1} ⇒ all aᵢ ∈ 𝔪`.

Together: `κ[X,Y] → gr_𝔪 A`, `X ↦ x̄, Y ↦ ȳ` is bijective in every degree, i.e.
`gr_𝔪 A ≅ κ[X,Y]`. Lengths: RequestProject/Deligne/Noether/Regular2Length.lean.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

/-- A Noetherian local ring of dimension `≥ 1` with principal maximal ideal is a domain. -/
theorem isDomain_of_maximalIdeal_span_singleton {B : Type*} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (t : B) (ht : maximalIdeal B = Ideal.span {t}) (hd : 1 ≤ ringKrullDim B) :
    IsDomain B ∧ t ≠ 0 := by
  have hnot : ¬ Ring.KrullDimLE 0 B := by
    intro h
    have h0 : ringKrullDim B ≤ (0 : ℕ) := Ring.krullDimLE_iff.mp h
    have := hd.trans h0
    norm_num at this
  obtain ⟨P, hP, hPmax⟩ : ∃ P : Ideal B, P.IsPrime ∧ ¬ P.IsMaximal := by
    by_contra hc
    push_neg at hc
    exact hnot (Ring.krullDimLE_zero_iff.mpr fun P hP => hc P hP)
  have htP : t ∉ P := by
    intro htP
    apply hPmax
    have : P = maximalIdeal B :=
      le_antisymm (le_maximalIdeal hP.ne_top) (by rw [ht, Ideal.span_le]; simpa using htP)
    rw [this]; exact maximalIdeal.isMaximal B
  have hle : P ≤ maximalIdeal B • P := by
    intro a ha
    have ham : a ∈ maximalIdeal B := le_maximalIdeal hP.ne_top ha
    rw [ht, Ideal.mem_span_singleton'] at ham
    obtain ⟨b, rfl⟩ := ham
    have hb : b ∈ P := (hP.mem_or_mem ha).resolve_right htP
    rw [ht, Ideal.smul_eq_mul, mul_comm]
    exact Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self t)
  have hbot : P = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) P
      (IsNoetherian.noetherian P) hle (maximalIdeal_le_jacobson _)
  subst hbot
  refine ⟨IsDomain.of_bot_isPrime B, fun h0 => hPmax ?_⟩
  rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at ht
  rw [← ht]; exact maximalIdeal.isMaximal B
variable {A : Type*} [CommRing A]

/-- `(x,y)^{n+1} ⊆ x·(x,y)^n + (y^{n+1})`. -/
theorem pow_succ_le_span_mul_sup (x y : A) (n : ℕ) :
    Ideal.span {x, y} ^ (n + 1) ≤ Ideal.span {x} * Ideal.span {x, y} ^ n ⊔ Ideal.span {y ^ (n + 1)} := by
  induction n with
  | zero => simp [Ideal.span_insert]
  | succ n ih =>
    have hy : y ^ (n + 1) ∈ Ideal.span {x, y} ^ (n + 1) :=
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _
    calc Ideal.span {x, y} ^ (n + 1 + 1) = Ideal.span {x, y} * Ideal.span {x, y} ^ (n + 1) :=
          pow_succ' _ _
      _ ≤ Ideal.span {x, y} * (Ideal.span {x} * Ideal.span {x, y} ^ n ⊔ Ideal.span {y ^ (n + 1)}) :=
          Ideal.mul_mono_right ih
      _ = Ideal.span {x, y} * (Ideal.span {x} * Ideal.span {x, y} ^ n) ⊔
            Ideal.span {x, y} * Ideal.span {y ^ (n + 1)} := Ideal.mul_sup _ _ _
      _ ≤ _ := by
          refine sup_le ?_ ?_
          · rw [mul_left_comm, ← pow_succ']; exact le_sup_left
          · rw [Ideal.span_insert, Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton,
              Ideal.span_singleton_mul_span_singleton, ← pow_succ']
            refine sup_le ?_ le_sup_right
            rw [Ideal.span_singleton_le_iff_mem]
            exact Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) (by rwa [← Ideal.span_insert]))

/-- `(x,y)^d` is spanned by the monomials `xⁱ y^{d-i}` (surjectivity of `κ[X,Y]_d → gr_d`). -/
theorem exists_form_of_mem_pow (x y : A) : ∀ (d : ℕ) (z : A), z ∈ Ideal.span {x, y} ^ d →
    ∃ b : ℕ → A, z = ∑ i ∈ Finset.range (d + 1), b i * x ^ i * y ^ (d - i) := by
  intro d
  induction d with
  | zero => intro z _; exact ⟨fun _ => z, by simp⟩
  | succ d ih =>
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (pow_succ_le_span_mul_sup x y d hz)
    obtain ⟨u, hu, rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨b, rfl⟩ := ih u hu
    refine ⟨fun | 0 => c | i + 1 => b i, ?_⟩
    symm
    rw [Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Nat.add_sub_add_right]; ring
    · simp

section Regular2

variable [IsDomain A] {x y : A}

/-- **Colon property.** If `y^m b ∈ (x) ⇒ b ∈ (x)` (i.e. `A/(x)` is a domain with `ȳ ≠ 0`),
then `x w ∈ (x,y)^{n+1} ⇒ w ∈ (x,y)^n`. -/
theorem mem_pow_of_mul_mem_pow_succ (hB : ∀ (m : ℕ) (b : A), b * y ^ m ∈ Ideal.span {x} → b ∈ Ideal.span {x})
    (hx : x ≠ 0) (n : ℕ) (w : A) (hw : x * w ∈ Ideal.span {x, y} ^ (n + 1)) :
    w ∈ Ideal.span {x, y} ^ n := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (pow_succ_le_span_mul_sup x y n hw)
  obtain ⟨u, hu, rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  have hb : b ∈ Ideal.span {x} := hB (n + 1) b (by
    rw [Ideal.mem_span_singleton']; exact ⟨w - u, by linear_combination -hpq⟩)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hwu : w = u + c * y ^ (n + 1) := by
    apply mul_left_cancel₀ hx
    linear_combination -hpq
  rw [hwu]
  refine Ideal.add_mem _ hu (Ideal.mul_mem_left _ _ ?_)
  rw [pow_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)

/-- **`gr_𝔪 A` is the polynomial ring (injectivity of `κ[X,Y] → gr_𝔪 A` in every degree).**
If `Σ_{i ≤ d} aᵢ xⁱ y^{d-i} ∈ (x,y)^{d+1}` then every `aᵢ ∈ (x,y)`. -/
theorem coeff_mem_of_form_mem_pow_succ
    (hB : ∀ (m : ℕ) (b : A), b * y ^ m ∈ Ideal.span {x} → b ∈ Ideal.span {x}) (hx : x ≠ 0) :
    ∀ (d : ℕ) (a : ℕ → A), (∑ i ∈ Finset.range (d + 1), a i * x ^ i * y ^ (d - i)) ∈
      Ideal.span {x, y} ^ (d + 1) → ∀ i ≤ d, a i ∈ Ideal.span {x, y} := by
  intro d
  induction d with
  | zero =>
    intro a h i hi
    obtain rfl : i = 0 := by omega
    simpa using h
  | succ d ih =>
    intro a h
    set G : A := ∑ i ∈ Finset.range (d + 1), a (i + 1) * x ^ i * y ^ (d - i) with hG
    have hsplit : (∑ i ∈ Finset.range (d + 1 + 1), a i * x ^ i * y ^ (d + 1 - i)) =
        x * G + a 0 * y ^ (d + 1) := by
      rw [Finset.sum_range_succ', hG, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_add_right]; ring
      · simp
    rw [hsplit] at h
    have hy1 : y ∈ Ideal.span {x, y} := Ideal.subset_span (by simp)
    have ha0 : a 0 ∈ Ideal.span {x, y} := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (pow_succ_le_span_mul_sup x y (d + 1) h)
      obtain ⟨u, -, rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have hb : a 0 - b * y ∈ Ideal.span {x} := hB (d + 1) _ (by
        rw [Ideal.mem_span_singleton']; exact ⟨u - G, by linear_combination hpq⟩)
      have : a 0 = (a 0 - b * y) + b * y := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.span_mono (by simp) hb) (Ideal.mul_mem_left _ _ hy1)
    have hxG : x * G ∈ Ideal.span {x, y} ^ (d + 1 + 1) := by
      have h0 : a 0 * y ^ (d + 1) ∈ Ideal.span {x, y} ^ (d + 1 + 1) := by
        rw [pow_succ']; exact Ideal.mul_mem_mul ha0 (Ideal.pow_mem_pow hy1 _)
      have : x * G = (x * G + a 0 * y ^ (d + 1)) - a 0 * y ^ (d + 1) := by ring
      rw [this]; exact Ideal.sub_mem _ h h0
    have hGm := mem_pow_of_mul_mem_pow_succ hB hx (d + 1) G hxG
    have hrest := ih (fun i => a (i + 1)) hGm
    intro i hi
    cases i with
    | zero => exact ha0
    | succ i => exact hrest i (by omega)


end Regular2

section Setup

variable [IsNoetherianRing A] [IsLocalRing A]

/-- `1 ≤ d` from `2 ≤ d + 1` in `WithBot ℕ∞`. -/
theorem one_le_of_two_le_add_one {d : WithBot ℕ∞} (h : (2 : WithBot ℕ∞) ≤ d + 1) : 1 ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by simpa using h
      have h3 : 2 ≤ n + 1 := by exact_mod_cast h2
      have h4 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast (show 1 ≤ n by omega)
      simpa using h4

/-- In a local ring of dimension 2 with `𝔪 = (x,y)`: `A/(x)` is a domain and `ȳ ≠ 0` there, in
the form `b·y^m ∈ (x) ⇒ b ∈ (x)`. -/
theorem quot_cancel_of_regular2 {x y : A} (hm : maximalIdeal A = Ideal.span {x, y})
    (hdim : ringKrullDim A = 2) :
    ∀ (m : ℕ) (b : A), b * y ^ m ∈ Ideal.span {x} → b ∈ Ideal.span {x} := by
  have hxm : x ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have hne : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hxm
  haveI : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hmB : maximalIdeal (A ⧸ Ideal.span {x}) = Ideal.span {q y} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, hm, Ideal.map_span,
      Set.image_pair, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x),
      Ideal.span_insert_zero]
  have hd : 1 ≤ ringKrullDim (A ⧸ Ideal.span {x}) := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset A) (by
      intro z hz
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      rw [hz, ← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hxm)
    rw [hdim, Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at h
    exact one_le_of_two_le_add_one h
  obtain ⟨hdom, hy0⟩ := isDomain_of_maximalIdeal_span_singleton (q y) hmB hd
  intro m b hb
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hb ⊢
  change q (b * y ^ m) = 0 at hb
  rw [map_mul, map_pow] at hb
  exact (mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hy0)

/-- A regular local ring of dimension 2 has `𝔪 = (x,y)` with `x ≠ 0`. -/
theorem exists_regular2_params (hreg : (maximalIdeal A).spanFinrank = 2) :
    ∃ x y : A, maximalIdeal A = Ideal.span {x, y} ∧ x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_set_encard_eq_spanFinrank
  rw [hreg] at hs
  obtain ⟨x, y, -, rfl⟩ := Set.encard_eq_two.mp hs
  refine ⟨x, y, hspan.symm, ?_, ?_⟩
  · rintro rfl
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_singleton y)
    rw [Submodule.span_insert_zero] at hspan
    rw [hspan, hreg, Set.ncard_singleton] at h1
    omega
  · rintro rfl
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_singleton x)
    rw [Set.pair_comm, Submodule.span_insert_zero] at hspan
    rw [hspan, hreg, Set.ncard_singleton] at h1
    omega

end Setup


end ArithCoh.Deligne.Noether
