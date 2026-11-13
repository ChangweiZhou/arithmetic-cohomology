module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import RequestProject.Faltings.Calculus.FiniteFieldSquareCoverContrast

@[expose] public section

/-! # Z21 (Z lane, milestone M21a): the closing remark of §8

Faltings 1984, p.424 [p✓]: "*Remark.* The behaviour in (b) is different from the corresponding
results for curves over a finite field or for number fields."

## The pinned claim

Theorem 9(b) (p.423): for a covering `φ : X' → X` of degree `m` with `g' − 1 ≥ m(g − 1)`, the
irreducible `E` on `X` that have a lift `E'` with residue degree `[E' : E] < √m` have Dirichlet
density **zero**. The remark says that the analogous sets have **positive** density in the two
classical settings. We formalize one honest instance of each.

* **Number fields** (`faltingsZeta_numberField_contrast`). Take the cover `Spec 𝓞_K → Spec ℤ`
  with `K = ℚ(ζ_m)`, `m ≥ 3`, of degree `[K:ℚ] = φ(m) ≥ 2`. Every prime `p ≡ 1 (mod m)` has
  all its primes `P | p` of residue degree `1 < √[K:ℚ]`
  (`faltingsZetaCyclotomic_inertiaDeg_eq_one`, from Mathlib's
  `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd`). The set of these primes has positive
  analytic density `1/φ(m)`:
  `(x − 1)·Σ_{p ≡ 1 (m)} log p · p^{−x} → 1/φ(m)` as `x → 1⁺`
  (`faltingsZeta_primesOneModDensity`). This is the logarithmically weighted Dirichlet density,
  derived from Mathlib's Dirichlet-theorem analysis (`continuousOn_LFunctionResidueClassAux`); the
  prime powers are removed with `summable_residueClass_non_primes_div`. General Chebotarev is not
  claimed.
* **Finite fields** (`faltingsZeta_finiteField_contrast`). For the degree-2 cover `t ↦ t²` of the
  affine line over any finite field `F` (residue degree `1 < √2`), at least half of the
  `F`-points of the target have an `F`-rational lift. This re-exports the `[src]` count
  `finite_field_square_cover_positive_point_fraction`; it is a point-count statement for each
  `F`, not the closed-point Dirichlet density over all degrees (which needs function-field
  Chebotarev and is not claimed).

No heat-operator spectral zeta (`Arch/*Zeta*`) is used (decision 9).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped NumberField

namespace ArithCoh.Faltings.Zeta

/-! ## Number fields: residue degree one above `p ≡ 1 (mod m)` in `ℚ(ζ_m)` -/

section Cyclotomic

theorem faltingsZeta_not_dvd_of_eq_one {m p : ℕ} (hp : p.Prime) (hpm : (p : ZMod m) = 1) :
    ¬ p ∣ m := by
  intro hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have h := congrArg (ZMod.castHom hdvd (ZMod p)) hpm
  rw [map_natCast, ZMod.natCast_self, map_one] at h
  exact zero_ne_one h

/-- In `K = ℚ(ζ_m)`, every prime `P` above a rational prime `p ≡ 1 (mod m)` has residue degree
`1`, while the degree of the cover is `φ(m) > 1` once `m ≥ 3`; so `1 < √[K:ℚ]`. -/
theorem faltingsZetaCyclotomic_inertiaDeg_eq_one (m : ℕ) [NeZero m] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {m} ℚ K] (p : ℕ) [hp : Fact p.Prime]
    (hpm : (p : ZMod m) = 1) (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.inertiaDeg (Ideal.span {(p : ℤ)}) P = 1 := by
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P
    (faltingsZeta_not_dvd_of_eq_one hp.out hpm), hpm, orderOf_one]

theorem faltingsZetaCyclotomic_one_lt_sqrt_degree (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    (1 : ℝ) < Real.sqrt (Module.finrank ℚ K) := by
  rw [IsCyclotomicExtension.Rat.finrank m K]
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hne : m.totient ≠ 1 := by
    rw [Ne, Nat.totient_eq_one_iff]
    omega
  have h2 : (2 : ℝ) ≤ m.totient := by exact_mod_cast (by omega : 2 ≤ m.totient)
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith)

end Cyclotomic

/-! ## Number fields: positive analytic density of the primes `p ≡ 1 (mod m)` -/

section Density

open ArithmeticFunction.vonMangoldt LSeries
open scoped LSeries.notation

/-- `Σ_{p prime, p ≡ a (m)} log p · p^{−x}`. -/
def faltingsZetaPrimeClassSum (m : ℕ) (a : ZMod m) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime ∧ (n : ZMod m) = a then Real.log n / (n : ℝ) ^ x else 0

theorem faltingsZeta_term_ofReal (f : ℕ → ℝ) (hf0 : f 0 = 0) (x : ℝ) (n : ℕ) :
    LSeries.term (fun k => (f k : ℂ)) (x : ℂ) n = ((f n / (n : ℝ) ^ x : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, hf0]
  · rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp

variable {m : ℕ} [NeZero m]

theorem faltingsZeta_residueClass_summable (a : ZMod m) {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ x) := by
  have hΛ : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ x) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (x : ℂ)) (by simpa using hx)
    have h' : Summable (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)) := by
      refine h.congr (fun n => ?_)
      exact faltingsZeta_term_ofReal (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) (by simp) x n
    exact (Complex.summable_ofReal).mp h'
  refine hΛ.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · exact div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · exact div_le_div_of_nonneg_right (residueClass_le a n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem faltingsZeta_LSeries_residueClass_ofReal (a : ZMod m) {x : ℝ} (hx : 1 < x) :
    L ↗(residueClass a) (x : ℂ) =
      ((∑' n : ℕ, residueClass a n / (n : ℝ) ^ x : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  exact faltingsZeta_term_ofReal (residueClass a) (by simp) x n

/-- The von Mangoldt residue-class series has the simple pole `φ(m)⁻¹/(x − 1)` at `x = 1`. -/
theorem faltingsZeta_residueClass_density (a : ZMod m) (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (x - 1) * ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x)
      (𝓝[>] 1) (𝓝 ((m.totient : ℝ)⁻¹)) := by
  have hcont : ContinuousWithinAt (LFunctionResidueClassAux a) {s : ℂ | 1 ≤ s.re} 1 :=
    (continuousOn_LFunctionResidueClassAux a) 1 (by simp)
  have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Complex.ofReal_re]
      exact le_of_lt hx
  have hAux : Tendsto (fun x : ℝ => LFunctionResidueClassAux a (x : ℂ)) (𝓝[>] 1)
      (𝓝 (LFunctionResidueClassAux a 1)) := hcont.tendsto.comp hmap
  have hxm1 : Tendsto (fun x : ℝ => ((x : ℂ) - 1)) (𝓝[>] 1) (𝓝 0) := by
    have := ((Complex.continuous_ofReal.sub (continuous_const (y := (1:ℂ)))).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
    simpa using this
  have hC : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * LFunctionResidueClassAux a (x : ℂ) +
      (m.totient : ℂ)⁻¹) (𝓝[>] 1) (𝓝 (0 * LFunctionResidueClassAux a 1 + (m.totient : ℂ)⁻¹)) :=
    (hxm1.mul hAux).add tendsto_const_nhds
  rw [zero_mul, zero_add] at hC
  have hRe := (Complex.continuous_re.tendsto _).comp hC
  simp only [Function.comp_def] at hRe
  have hRe' : ((m.totient : ℂ)⁻¹).re = (m.totient : ℝ)⁻¹ := by
    rw [show ((m.totient : ℂ)⁻¹) = (((m.totient : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hRe'] at hRe
  refine hRe.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx1 : 1 < x := hx
  have hEq := eqOn_LFunctionResidueClassAux ha (show (x : ℂ) ∈ {s : ℂ | 1 < s.re} by simpa)
  simp only at hEq
  rw [faltingsZeta_LSeries_residueClass_ofReal a hx1] at hEq
  have hne : (x : ℂ) - 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have key : ((x : ℂ) - 1) * LFunctionResidueClassAux a (x : ℂ) + (m.totient : ℂ)⁻¹ =
      ((((x - 1) * ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) : ℝ) : ℂ) := by
    rw [hEq]
    push_cast
    field_simp
    ring
  rw [key, Complex.ofReal_re]

/-- **Positive analytic density of the primes in a residue class `a` (a unit mod `m`):**
`(x − 1)·Σ_{p ≡ a (m)} log p · p^{−x} → 1/φ(m)` as `x → 1⁺`. -/
theorem faltingsZeta_primeClassDensity (a : ZMod m) (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (x - 1) * faltingsZetaPrimeClassSum m a x)
      (𝓝[>] 1) (𝓝 ((m.totient : ℝ)⁻¹)) := by
  set NP : ℕ → ℝ := fun n => if n.Prime then 0 else residueClass a n with hNP
  have hNPnn : ∀ n, 0 ≤ NP n := by
    intro n; simp only [hNP]; split_ifs
    · exact le_rfl
    · exact residueClass_nonneg a n
  have hB := summable_residueClass_non_primes_div a
  set B : ℝ := ∑' n : ℕ, NP n / n with hBdef
  -- termwise decomposition
  have hsplit : ∀ x : ℝ, ∀ n : ℕ, residueClass a n / (n : ℝ) ^ x =
      (if n.Prime ∧ (n : ZMod m) = a then Real.log n / (n : ℝ) ^ x else 0) +
        NP n / (n : ℝ) ^ x := by
    intro x n
    by_cases hn : n.Prime
    · have hNP0 : NP n = 0 := by simp [hNP, hn]
      rw [hNP0, zero_div, add_zero]
      by_cases hc : (n : ZMod m) = a
      · rw [if_pos ⟨hn, hc⟩, residueClass, Set.indicator_of_mem (by simpa using hc),
          ArithmeticFunction.vonMangoldt_apply_prime hn]
      · rw [if_neg (fun h => hc h.2), residueClass, Set.indicator_of_notMem (by simpa using hc),
          zero_div]
    · rw [if_neg (fun h => hn h.1), zero_add]
      simp [hNP, hn]
  have hNPle : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, NP n / (n : ℝ) ^ x ≤ NP n / n := by
    intro x hx n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : x ≠ 0)]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_le_div_of_nonneg_left (hNPnn n) (by positivity)
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le hn1 hx
  have hNPsum : ∀ x : ℝ, 1 ≤ x → Summable (fun n : ℕ => NP n / (n : ℝ) ^ x) := by
    intro x hx
    exact hB.of_nonneg_of_le
      (fun n => div_nonneg (hNPnn n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (hNPle x hx)
  have hNPbound : ∀ x : ℝ, 1 ≤ x → 0 ≤ ∑' n : ℕ, NP n / (n : ℝ) ^ x ∧
      ∑' n : ℕ, NP n / (n : ℝ) ^ x ≤ B := by
    intro x hx
    refine ⟨tsum_nonneg (fun n => div_nonneg (hNPnn n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)), ?_⟩
    exact (hNPsum x hx).tsum_le_tsum (hNPle x hx) hB
  -- the series identity `P = R − NP`
  have hP : ∀ x : ℝ, 1 < x → faltingsZetaPrimeClassSum m a x =
      (∑' n : ℕ, residueClass a n / (n : ℝ) ^ x) - ∑' n : ℕ, NP n / (n : ℝ) ^ x := by
    intro x hx
    have hR := faltingsZeta_residueClass_summable a hx
    have hN := hNPsum x hx.le
    have hPs : Summable (fun n : ℕ =>
        if n.Prime ∧ (n : ZMod m) = a then Real.log n / (n : ℝ) ^ x else 0) := by
      refine (hR.sub hN).congr (fun n => ?_)
      rw [hsplit x n]
      ring
    unfold faltingsZetaPrimeClassSum
    rw [eq_sub_iff_add_eq, ← hPs.tsum_add hN]
    exact tsum_congr (fun n => (hsplit x n).symm)
  -- the non-prime part is killed by `x − 1`
  have hNPlim : Tendsto (fun x : ℝ => (x - 1) * ∑' n : ℕ, NP n / (n : ℝ) ^ x) (𝓝[>] 1)
      (𝓝 0) := by
    have hup : Tendsto (fun x : ℝ => (x - 1) * B) (𝓝[>] 1) (𝓝 0) := by
      have := ((continuous_id.sub continuous_const).mul continuous_const).tendsto (1 : ℝ)
        (f := fun x : ℝ => (x - 1) * B)
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : 1 < x := hx
      exact mul_nonneg (by linarith) (hNPbound x hx1.le).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx1 : 1 < x := hx
      exact mul_le_mul_of_nonneg_left (hNPbound x hx1.le).2 (by linarith)
  have hmain := (faltingsZeta_residueClass_density a ha).sub hNPlim
  rw [sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hP x hx]
  ring

/-- The primes `p ≡ 1 (mod m)` have analytic density `1/φ(m) > 0`. -/
theorem faltingsZeta_primesOneModDensity :
    0 < ((m.totient : ℝ)⁻¹) ∧
      Tendsto (fun x : ℝ => (x - 1) * faltingsZetaPrimeClassSum m 1 x)
        (𝓝[>] 1) (𝓝 ((m.totient : ℝ)⁻¹)) := by
  refine ⟨inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero
    (NeZero.ne m))), faltingsZeta_primeClassDensity 1 isUnit_one⟩

end Density

/-! ## The two contrasts -/

/-- **Z21, number fields.** For `K = ℚ(ζ_m)` with `m ≥ 3`: the degree of the cover satisfies
`1 < √[K:ℚ]`; every prime `P` above every rational prime `p ≡ 1 (mod m)` has residue degree `1`;
and these `p` have positive analytic density `1/φ(m)`. In Theorem 9(b) the analogous set of
divisors with a lift of residue degree `< √m` has density zero. -/
theorem faltingsZeta_numberField_contrast (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    (1 : ℝ) < Real.sqrt (Module.finrank ℚ K) ∧
      (∀ (p : ℕ) [Fact p.Prime], (p : ZMod m) = 1 →
        ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})],
          Ideal.inertiaDeg (Ideal.span {(p : ℤ)}) P = 1) ∧
      0 < ((m.totient : ℝ)⁻¹) ∧
      Tendsto (fun x : ℝ => (x - 1) * faltingsZetaPrimeClassSum m 1 x)
        (𝓝[>] 1) (𝓝 ((m.totient : ℝ)⁻¹)) :=
  ⟨faltingsZetaCyclotomic_one_lt_sqrt_degree m hm K,
    fun p _ hpm P _ _ => faltingsZetaCyclotomic_inertiaDeg_eq_one m K p hpm P,
    faltingsZeta_primesOneModDensity⟩

/-- **Z21, finite fields.** For the degree-2 cover `t ↦ t²` over a finite field `F` (residue
degree `1 < √2`), at least half of the `F`-points of the target lift to `F`-points
(re-export of the `[src]` count). -/
theorem faltingsZeta_finiteField_contrast (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card F ≤ 2 * ((Finset.univ : Finset F).image (fun x : F => x * x)).card := by
  convert ArithCoh.Faltings.Calculus.finite_field_square_cover_positive_point_fraction (F := F)

end ArithCoh.Faltings.Zeta
