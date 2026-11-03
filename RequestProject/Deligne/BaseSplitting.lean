import RequestProject.Deligne.UniversalModel
import RequestProject.Deligne.LocSign
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The disconnected-base splitting (D1e, part 1)

`exists_universal_model` (D1d) assumes that `Spec R` is connected, so that the model term `P⁰`
has constant rank. This file removes that assumption.

* `rankIdem R P v`: for `P` finite projective, the idempotent cutting out the clopen set
  `{p | rank_p P = v}` (`mem_basicOpen_rankIdem`).
* `rankValues R P`: the finite set of ranks that occur. The family `(rankIdem R P v)_{v ∈ rankValues}`
  is a complete family of orthogonal idempotents (`rankIdem_mul_of_ne`, `sum_rankIdem`).
* `hasRank_away_rankIdem`: over `R_v = R[1/e_v]`, the module `R_v ⊗ P` has constant rank `v`.
* `away_prod_bijective`: `R → ∏_v R_v` is bijective for any complete orthogonal family of
  idempotents (the ring splits as `R ≅ ∏_v R_v`).
* **`exists_universal_model_split`** (Mumford's lemma over an arbitrary noetherian base). A flat
  two-term complex with finitely generated cohomology has a universal perfect model
  `(P⁰ → Rⁿ) → C`. Its ranks are constant on each piece `R_v` of a finite decomposition
  `R ≅ ∏_v R_v`: rank `v` for `P⁰` and `n` for `Rⁿ`. The determinant `det Rf_*` is then
  defined piecewise, with the locally constant degree `v − n` of D2b's `LocDeg`.

**Reuse.** This uses D1d (`mumP0`, `mum_isQIso`, `IsQIso.baseChange_of_flat`). From Mathlib it
uses `exists_idempotent_basicOpen_eq_of_isClopen`, `basicOpen_injOn_isIdempotentElem`,
`isLocallyConstant_rankAtStalk` and `rankAtStalk_baseChange`.
-/

noncomputable section

open PrimeSpectrum Module TensorProduct

namespace ArithCoh.Deligne

universe u

variable {R : Type u} [CommRing R]

/-! ### Idempotents of a complete orthogonal family -/

lemma idem_eq_one_of_isUnit {S : Type*} [CommRing S] {e : S} (he : IsIdempotentElem e)
    (hu : IsUnit e) : e = 1 :=
  hu.mul_left_cancel (he.eq.trans (mul_one e).symm)

/-- In `R[1/e]`, the idempotent `e` becomes `1`. -/
lemma algebraMap_away_self {e : R} (he : IsIdempotentElem e) :
    algebraMap R (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap R (Localization.Away e) e) := IsLocalization.Away.algebraMap_isUnit e
  exact idem_eq_one_of_isUnit (he.map (algebraMap R _)) hu

/-- In `R[1/e]`, an element killed by `e` becomes `0`. -/
lemma algebraMap_away_eq_zero {e f : R} (he : IsIdempotentElem e) (hf : e * f = 0) :
    algebraMap R (Localization.Away e) f = 0 := by
  have := congrArg (algebraMap R (Localization.Away e)) hf
  rwa [map_mul, algebraMap_away_self he, one_mul, map_zero] at this

/-- **The ring splits** along a complete family of orthogonal idempotents:
`R → ∏ₖ R[1/eₖ]` is bijective. -/
theorem away_prod_bijective {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → R)
    (hidem : ∀ k, IsIdempotentElem (e k)) (horth : ∀ k l, k ≠ l → e k * e l = 0)
    (hsum : ∑ k, e k = 1) :
    Function.Bijective (fun r : R => fun k => algebraMap R (Localization.Away (e k)) r) := by
  constructor
  · intro r s hrs
    rw [← sub_eq_zero]
    have hk : ∀ k, e k * (r - s) = 0 := by
      intro k
      have h := congrFun hrs k
      simp only at h
      rw [← sub_eq_zero, ← map_sub] at h
      obtain ⟨⟨_, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (e k)) _ _).mp h
      change e k ^ n * (r - s) = 0 at hm
      rcases n with _ | n
      · rw [pow_zero, one_mul] at hm; rw [hm, mul_zero]
      · rwa [(hidem k).pow_succ_eq] at hm
    calc r - s = (∑ k, e k) * (r - s) := by rw [hsum, one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun k _ => hk k
  · intro x
    have hx : ∀ k, ∃ a : R, algebraMap R (Localization.Away (e k)) a = x k := by
      intro k
      obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.mk'_surjective (Submonoid.powers (e k)) (x k)
      change IsLocalization.mk' (Localization.Away (e k)) a m = x k at ha
      obtain ⟨n, hn⟩ := m.2
      refine ⟨a, ?_⟩
      rw [← ha, IsLocalization.mk'_eq_mul_mk'_one, eq_comm]
      have : IsLocalization.mk' (Localization.Away (e k)) (1 : R) m = 1 := by
        rw [IsLocalization.mk'_eq_iff_eq_mul, one_mul, map_one, ← hn, map_pow,
          algebraMap_away_self (hidem k), one_pow]
      rw [this, mul_one]
    choose a ha using hx
    refine ⟨∑ k, e k * a k, funext fun l => ?_⟩
    simp only [map_sum, map_mul]
    rw [Finset.sum_eq_single l, algebraMap_away_self (hidem l), one_mul, ha]
    · intro k _ hkl
      rw [algebraMap_away_eq_zero (hidem l) (horth l k (Ne.symm hkl)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h

/-! ### The rank idempotents -/

variable (P : Type*) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
  [Module.Projective R P]

lemma isClopen_rankFiber (v : ℕ) : IsClopen {p : PrimeSpectrum R | rankAtStalk (R := R) P p = v} :=
  (Module.isLocallyConstant_rankAtStalk (R := R) (M := P)).isClopen_fiber v

variable (R)

/-- The idempotent of `{p | rank_p P = v}`. -/
def rankIdem (v : ℕ) : R :=
  Classical.choose (exists_idempotent_basicOpen_eq_of_isClopen (isClopen_rankFiber P v))

lemma rankIdem_spec (v : ℕ) : IsIdempotentElem (rankIdem R P v) ∧
    ({p : PrimeSpectrum R | rankAtStalk (R := R) P p = v} : Set (PrimeSpectrum R)) =
      (basicOpen (rankIdem R P v) : Set (PrimeSpectrum R)) :=
  Classical.choose_spec (exists_idempotent_basicOpen_eq_of_isClopen (isClopen_rankFiber P v))

lemma rankIdem_idem (v : ℕ) : IsIdempotentElem (rankIdem R P v) := (rankIdem_spec R P v).1

lemma mem_basicOpen_rankIdem (v : ℕ) (p : PrimeSpectrum R) :
    rankIdem R P v ∉ p.asIdeal ↔ rankAtStalk (R := R) P p = v := by
  have := congrArg (p ∈ ·) (rankIdem_spec R P v).2
  simp only [Set.mem_setOf_eq, eq_iff_iff] at this
  rw [this]
  rfl

lemma rankIdem_mul_of_ne {v w : ℕ} (h : v ≠ w) : rankIdem R P v * rankIdem R P w = 0 := by
  have hi : IsIdempotentElem (rankIdem R P v * rankIdem R P w) :=
    (rankIdem_idem R P v).mul (rankIdem_idem R P w)
  apply basicOpen_injOn_isIdempotentElem hi (IsIdempotentElem.zero)
  rw [basicOpen_zero]
  ext p
  simp only [basicOpen_mul, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    mem_basicOpen, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hw
  rw [mem_basicOpen_rankIdem] at hv hw
  exact h (hv.symm.trans hw)

/-- The finite set of ranks of `P`. -/
def rankValues : Finset ℕ :=
  ((Module.isLocallyConstant_rankAtStalk (R := R) (M := P)).range_finite).toFinset

lemma rank_mem_rankValues (p : PrimeSpectrum R) : rankAtStalk (R := R) P p ∈ rankValues R P := by
  simp [rankValues]

lemma rankIdem_mul_sum (v : ℕ) (hv : v ∈ rankValues R P) :
    rankIdem R P v * ∑ w ∈ rankValues R P, rankIdem R P w = rankIdem R P v := by
  rw [Finset.mul_sum, Finset.sum_eq_single v, (rankIdem_idem R P v).eq]
  · intro w _ hwv; exact rankIdem_mul_of_ne R P (Ne.symm hwv)
  · intro h; exact absurd hv h

/-- **The rank idempotents sum to `1`.** -/
theorem sum_rankIdem : ∑ v ∈ rankValues R P, rankIdem R P v = 1 := by
  set s := ∑ v ∈ rankValues R P, rankIdem R P v
  have hs : IsIdempotentElem s := by
    change s * s = s
    conv_lhs => rw [show s = ∑ v ∈ rankValues R P, rankIdem R P v from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => rankIdem_mul_sum R P v hv
  apply basicOpen_injOn_isIdempotentElem hs IsIdempotentElem.one
  rw [basicOpen_one]
  ext p
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true, SetLike.mem_coe,
    mem_basicOpen]
  intro hp
  have hv := rank_mem_rankValues R P p
  have h1 : rankIdem R P (rankAtStalk (R := R) P p) ∉ p.asIdeal :=
    (mem_basicOpen_rankIdem R P _ p).mpr rfl
  apply h1
  rw [← rankIdem_mul_sum R P _ hv]
  exact p.asIdeal.mul_mem_left _ hp

/-- **Over `R[1/e_v]`, `P` has constant rank `v`.** -/
theorem hasRank_away_rankIdem (v : ℕ) :
    HasRank (R := Localization.Away (rankIdem R P v)) (Localization.Away (rankIdem R P v) ⊗[R] P) v := by
  intro q
  rw [rankAtStalk_baseChange, ← mem_basicOpen_rankIdem]
  intro h
  have hu : IsUnit (algebraMap R (Localization.Away (rankIdem R P v)) (rankIdem R P v)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

variable {R}

/-! ### Mumford's lemma over a disconnected base -/

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  (dC : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range dC)]
  [Module.Flat R C0] [Module.Flat R C1] [IsNoetherianRing R] [Module.Finite R (LinearMap.ker dC)]

/-- **Mumford's lemma over an arbitrary noetherian base.** The model `(P⁰ → Rⁿ) → C` of D1d is a
quasi-isomorphism after every base change. Its ranks are constant on each piece of the finite
splitting `R ≅ ∏_v R[1/e_v]` (complete orthogonal idempotents, ring bijection): `P⁰` has rank `v`
and `Rⁿ` rank `n` over `R[1/e_v]`. -/
theorem exists_universal_model_split :
    IsQIso (mumD dC) dC (mumU0 dC) (mumF dC) ∧
    (∀ (S : Type u) [CommRing S] [Algebra R S],
        IsQIso ((mumD dC).baseChange S) (dC.baseChange S) ((mumU0 dC).baseChange S)
          ((mumF dC).baseChange S)) ∧
    (∀ v ∈ rankValues R (mumP0 dC), IsIdempotentElem (rankIdem R (mumP0 dC) v)) ∧
    (∀ v w, v ≠ w → rankIdem R (mumP0 dC) v * rankIdem R (mumP0 dC) w = 0) ∧
    (∑ v ∈ rankValues R (mumP0 dC), rankIdem R (mumP0 dC) v = 1) ∧
    Function.Bijective (fun r : R => fun v : rankValues R (mumP0 dC) =>
      algebraMap R (Localization.Away (rankIdem R (mumP0 dC) v)) r) ∧
    (∀ v, HasRank (R := Localization.Away (rankIdem R (mumP0 dC) v))
        (Localization.Away (rankIdem R (mumP0 dC) v) ⊗[R] mumP0 dC) v ∧
      HasRank (R := Localization.Away (rankIdem R (mumP0 dC) v))
        (Localization.Away (rankIdem R (mumP0 dC) v) ⊗[R] (Fin (mumN dC) → R)) (mumN dC)) := by
  classical
  refine ⟨mum_isQIso dC, fun S _ _ => IsQIso.baseChange_of_flat S (mum_isQIso dC),
    fun v _ => rankIdem_idem R _ v, fun v w h => rankIdem_mul_of_ne R _ h, sum_rankIdem R _, ?_,
    fun v => ⟨hasRank_away_rankIdem R _ v, ?_⟩⟩
  · refine away_prod_bijective (fun v : rankValues R (mumP0 dC) => rankIdem R (mumP0 dC) v)
      (fun v => rankIdem_idem R _ _) (fun v w h => rankIdem_mul_of_ne R _ (fun h' => h (Subtype.ext h')))
      ?_
    rw [Finset.sum_coe_sort (rankValues R (mumP0 dC)) (rankIdem R (mumP0 dC))]
    exact sum_rankIdem R _
  · intro q
    rw [rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free]
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ((q.comap (algebraMap R _)).isPrime.ne_top (Subsingleton.elim _ _)).elim
    simp

end ArithCoh.Deligne
