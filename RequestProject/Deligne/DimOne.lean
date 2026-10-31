import RequestProject.Deligne.ArtinMonogenicLocal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# A06 M13: dimension one from local cyclicity of `Ω`

`R` a Noetherian `k`-algebra with `LocCyc k R` and residue fields `k` at maximal ideals.
* `exists_gen`: `Q ≤ (t) + Q²` for some `t ∈ Q` (M9's `cotDer` and `LocCyc.cyc`);
* `mem_minimalPrimes`: then `Q` is minimal over `(t)` (Nakayama);
* `height_le_one`: `ht Q ≤ 1` (Krull's principal ideal theorem);
* `minimal_of_lt`, `finite_primes`: a prime below a maximal ideal is minimal, so `V(a)` is finite
  when `a` avoids every minimal prime.
-/

noncomputable section
universe u
namespace ArithCoh.Deligne.A06.D1

open ArithCoh.Deligne.A06.LC

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- **`Q/Q²` is cyclic** at a maximal ideal with residue field `k` when `Ω_{R/k}` is locally cyclic. -/
theorem exists_gen (hL : LocCyc k R) (Q : Ideal R) [hQ : Q.IsMaximal]
    (hres : Function.Surjective (algebraMap k (R ⧸ Q))) :
    ∃ t ∈ Q, (Q : Submodule R R) ≤ Submodule.span R {t} ⊔ Q • Q := by
  obtain ⟨ω0, hω0⟩ := hL.cyc Q hQ
  let D' := (cotDer Q hres).liftKaehlerDifferential
  obtain ⟨π, hπ⟩ := Q.toCotangent_surjective (D' ω0)
  refine ⟨π, π.2, fun q hq => ?_⟩
  obtain ⟨b, hb⟩ := hω0 (KaehlerDifferential.D k R q)
  have hker : ∀ ω ∈ Q • (⊤ : Submodule R Ω[R⁄k]), D' ω = 0 := by
    intro ω hω
    refine Submodule.smul_induction_on hω (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [LinearMap.map_smul]
      obtain ⟨m, hm⟩ := Q.toCotangent_surjective (D' n)
      rw [← hm, ← map_smul, Ideal.toCotangent_eq_zero, SetLike.val_smul, smul_eq_mul, pow_two]
      exact Ideal.mul_mem_mul hr m.2
    · rw [map_add, hx, hy, add_zero]
  have h1 : Q.toCotangent ⟨q, hq⟩ = Q.toCotangent (b • π) := by
    have : cotDer Q hres q = Q.toCotangent ⟨q, hq⟩ := by
      change Q.toCotangent (subRes Q hres q) = _
      congr 1; ext; simp [resConst_of_mem Q hres hq]
    rw [← this, ← (cotDer Q hres).liftKaehlerDifferential_comp_D, LinearMap.map_smul, hπ]
    change D' (KaehlerDifferential.D k R q) = _
    have e : KaehlerDifferential.D k R q = b • ω0 + (KaehlerDifferential.D k R q - b • ω0) := by
      abel
    rw [e, map_add, hker _ hb, add_zero, LinearMap.map_smul]
  rw [Ideal.toCotangent_eq, pow_two] at h1
  have : q = b * π + (q - b * π) := by ring
  rw [this]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) h1

/-- `Q` is minimal over `(t)` when `Q ≤ (t) + Q²` (Nakayama: `r Q ⊆ (t)` with `r ∈ 1 + Q`). -/
theorem mem_minimalPrimes (Q : Ideal R) [hQ : Q.IsMaximal] {t : R} (ht : t ∈ Q)
    (hle : (Q : Submodule R R) ≤ Submodule.span R {t} ⊔ Q • Q) :
    Q ∈ (Ideal.span {t}).minimalPrimes := by
  obtain ⟨r, hr, hrQ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian Q) le_rfl hle
  refine ⟨⟨hQ.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr ht⟩, fun p ⟨hp, htp⟩ hpQ => ?_⟩
  intro q hq
  have hrq : r * q ∈ Ideal.span {t} := hrQ (Submodule.smul_mem_pointwise_smul q r _ hq)
  have hrQ' : r ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa using Q.sub_mem h hr))
  exact (hp.mem_or_mem (htp hrq)).resolve_left (fun h => hrQ' (hpQ h))

variable (hL : LocCyc k R) (hres : ∀ Q : Ideal R, Q.IsMaximal → Function.Surjective (algebraMap k (R ⧸ Q)))
include hL hres

/-- **Maximal ideals have height at most one** (Krull's principal ideal theorem). -/
theorem height_le_one (Q : Ideal R) [Q.IsMaximal] : Q.height ≤ 1 := by
  obtain ⟨t, ht, hle⟩ := exists_gen hL Q (hres Q inferInstance)
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q (mem_minimalPrimes Q ht hle)

/-- A prime strictly below a maximal ideal is minimal. -/
theorem minimal_of_lt {q Q : Ideal R} [q.IsPrime] [Q.IsMaximal] (h : q < Q) : q ∈ minimalPrimes R := by
  have := (Ideal.height_le_iff (n := 1)).mp (height_le_one hL hres Q) q inferInstance h
  rw [Ideal.height_eq_primeHeight] at this
  exact Ideal.primeHeight_eq_zero_iff.mp (ENat.lt_one_iff_eq_zero.mp this)

/-- **`V(a)` is finite** when `a` avoids every minimal prime. -/
theorem finite_primes (a : R) (ha : ∀ p ∈ minimalPrimes R, a ∉ p) :
    {p : Ideal R | p.IsPrime ∧ a ∈ p}.Finite := by
  have hmax : ∀ p : Ideal R, p.IsPrime → a ∈ p → p.IsMaximal := by
    intro p hp hap
    obtain ⟨Q, hQ, hpQ⟩ := Ideal.exists_le_maximal p hp.ne_top
    rcases eq_or_lt_of_le hpQ with e | lt
    · exact e ▸ hQ
    · exact absurd hap (ha p (minimal_of_lt hL hres lt))
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {a})).subset ?_
  rintro p ⟨hp, hap⟩
  refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem _).mpr hap⟩, fun p' ⟨hp', hap'⟩ hle => ?_⟩
  have := (hmax p' hp' ((Ideal.span_singleton_le_iff_mem _).mp hap')).eq_of_le hp.ne_top hle
  exact this.ge

end ArithCoh.Deligne.A06.D1
