import RequestProject.Zhang.IntersectionDeductions
import RequestProject.Faltings.RRVariation
import RequestProject.Faltings.Calculus.ArakelovInfiniteFibreExtension

/-!
# Zhang (1992), §§6–9 for a `ℤ`-module intersection pairing

`IntersectionDeductions.lean` states Zhang's deductions for a symmetric
real bilinear form on a real vector space `P` (`\widehat{Pic}(X) ⊗ ℝ`).
Faltings's divisor group on the Deligne branch is not a real vector space:
`FormalArakelovDivisor Prime InfinitePlace = (Prime →₀ ℤ) × (InfinitePlace → ℝ)`
has integral finite coefficients and real fibre coefficients, and its
pairing is an `ArithCoh.Faltings.AdditiveIntersection` (symmetric and
biadditive, no `ℝ`-linearity). This module restates the deductions for
such a pairing, using only natural/integer multiples, which is all that
Zhang's arguments need:

* `pair_nsmul_left/right`, `pair_zsmul_left/right`, `pair_twist_self`,
  `pair_left_twist`: the bookkeeping for `bL + aM`;
* **`additive_selfIntersection_nonneg_of_twists`** (Zhang §8, `L'·L' ≥ 0`)
  from the numerical core `quadratic_twist_nonneg`;
* **`ArakelovNef`** (relative + horizontal + archimedean semipositivity:
  `L·E ≥ 0` for every effective Arakelov divisor `E`) and
  **`nonneg_pair_of_effective_multiple`**: if some positive multiple of `D`
  is linearly equivalent to an effective divisor, through principal divisors
  that are orthogonal to everything, then `L·D ≥ 0` for every nef `L`.
  Combined: **`additive_selfIntersection_nonneg_of_effectivity`**, Zhang's §8
  step with the Theorem-2.1 input in the form "`D² > 0`, `deg D > 0` ⇒
  some `nD + div̂ f` is effective" (this is exactly the shape of Faltings's
  Corollary to Theorem 3, `FaltingsRRCorollaryConclusion`);
* the §9 algebraic core of Theorem 6.5 with integer degrees.

Nothing here is an assumption about arithmetic surfaces: the geometric
inputs are hypotheses of the theorems, named after their sources.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open ArithCoh.Faltings ArithCoh.Faltings.Calculus

section Pairing

variable {D : Type*} [AddCommGroup D] (I : AdditiveIntersection D)

/-- `x ↦ I.pair a x` as an additive map. -/
def pairRightHom (a : D) : D →+ ℝ where
  toFun := I.pair a
  map_zero' := I.zero_right a
  map_add' := I.add_right a

theorem pair_sum_right {ι : Type*} (a : D) (s : Finset ι) (f : ι → D) :
    I.pair a (∑ i ∈ s, f i) = ∑ i ∈ s, I.pair a (f i) :=
  map_sum (pairRightHom I a) f s

theorem pair_sum_left {ι : Type*} (a : D) (s : Finset ι) (f : ι → D) :
    I.pair (∑ i ∈ s, f i) a = ∑ i ∈ s, I.pair (f i) a := by
  rw [I.symm, pair_sum_right]
  exact Finset.sum_congr rfl fun i _ => I.symm _ _

theorem pair_nsmul_right (a b : D) (n : ℕ) : I.pair a (n • b) = n * I.pair a b := by
  have := (pairRightHom I a).map_nsmul b n
  simpa [pairRightHom, nsmul_eq_mul] using this

theorem pair_nsmul_left (a b : D) (n : ℕ) : I.pair (n • a) b = n * I.pair a b := by
  rw [I.symm, pair_nsmul_right, I.symm]

theorem pair_zsmul_right (a b : D) (n : ℤ) : I.pair a (n • b) = n * I.pair a b := by
  have := (pairRightHom I a).map_zsmul b n
  simpa [pairRightHom, zsmul_eq_mul] using this

theorem pair_zsmul_left (a b : D) (n : ℤ) : I.pair (n • a) b = n * I.pair a b := by
  rw [I.symm, pair_zsmul_right, I.symm]

theorem pair_twist_self (L M : D) (a b : ℕ) :
    I.pair (b • L + a • M) (b • L + a • M) =
      (b : ℝ) ^ 2 * I.pair L L + 2 * a * b * I.pair L M + (a : ℝ) ^ 2 * I.pair M M := by
  rw [I.add_left, I.add_right, I.add_right, pair_nsmul_left, pair_nsmul_left,
    pair_nsmul_left, pair_nsmul_left, pair_nsmul_right, pair_nsmul_right,
    pair_nsmul_right, pair_nsmul_right, I.symm M L]
  ring

theorem pair_left_twist (L M : D) (a b : ℕ) :
    I.pair L (b • L + a • M) = b * I.pair L L + a * I.pair L M := by
  rw [I.add_right, pair_nsmul_right, pair_nsmul_right]

/-- **Zhang, §8, `L'·L' ≥ 0`, for a `ℤ`-module pairing.** As
`selfIntersection_nonneg_of_twists`, with the twists `bL + aM` formed by
natural multiples. Only `a, b > 0` occur in `h21`. -/
theorem additive_selfIntersection_nonneg_of_twists (L M : D)
    (hMM : 0 < I.pair M M) (hLM : 0 ≤ I.pair L M)
    (h21 : ∀ a b : ℕ, 0 < a → 0 < b →
      0 < I.pair (b • L + a • M) (b • L + a • M) → 0 ≤ I.pair L (b • L + a • M)) :
    0 ≤ I.pair L L := by
  refine quadratic_twist_nonneg (I.pair L L) (I.pair L M) (I.pair M M) hMM hLM
    fun a b ha hb hpos => ?_
  have key := h21 a b ha hb (by rw [pair_twist_self]; exact hpos)
  rwa [pair_left_twist] at key

/-- **Effectivity transfers to the pairing with a nef class.** Let `Eff`
be a set of "effective" divisors with `L·E ≥ 0` for `E ∈ Eff`, and let
`Princ` be a set of divisors orthogonal to `L`. If `n • D + f ∈ Eff` for
some `n > 0` and `f ∈ Princ`, then `L·D ≥ 0`. -/
theorem nonneg_pair_of_effective_multiple (Eff Princ : Set D) (L Dv : D)
    (hnef : ∀ E ∈ Eff, 0 ≤ I.pair L E) (hprinc : ∀ f ∈ Princ, I.pair L f = 0)
    (heff : ∃ n : ℕ, 0 < n ∧ ∃ f ∈ Princ, n • Dv + f ∈ Eff) :
    0 ≤ I.pair L Dv := by
  obtain ⟨n, hn, f, hf, hE⟩ := heff
  have h := hnef _ hE
  rw [I.add_right, hprinc f hf, add_zero, pair_nsmul_right] at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact nonneg_of_mul_nonneg_right (by linarith) hnR

/-- **Zhang, §8, `L'·L' ≥ 0` from an effectivity theorem.** Let `deg` be
an additive degree. Suppose (`hEff`, the Theorem 2.1 input) that every
divisor `D'` with `D'² > 0` and `deg D' > 0` has a positive multiple which
is effective up to a principal divisor; that principal divisors are
orthogonal to `L`; and that `L` is nef (`L·E ≥ 0` for effective `E`) with
`deg L ≥ 0`. If `M² > 0`, `deg M > 0` and `L·M ≥ 0`, then `L² ≥ 0`. -/
theorem additive_selfIntersection_nonneg_of_effectivity (deg : D →+ ℝ)
    (Eff Princ : Set D) (L M : D)
    (hnef : ∀ E ∈ Eff, 0 ≤ I.pair L E) (hprinc : ∀ f ∈ Princ, I.pair L f = 0)
    (hEff : ∀ D' : D, 0 < I.pair D' D' → 0 < deg D' →
      ∃ n : ℕ, 0 < n ∧ ∃ f ∈ Princ, n • D' + f ∈ Eff)
    (hLdeg : 0 ≤ deg L) (hMdeg : 0 < deg M)
    (hMM : 0 < I.pair M M) (hLM : 0 ≤ I.pair L M) :
    0 ≤ I.pair L L := by
  refine additive_selfIntersection_nonneg_of_twists I L M hMM hLM fun a b ha _ hpos => ?_
  refine nonneg_pair_of_effective_multiple I Eff Princ L _ hnef hprinc (hEff _ hpos ?_)
  rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 ≤ (b : ℝ) * deg L := mul_nonneg (Nat.cast_nonneg b) hLdeg
  nlinarith

end Pairing

/-! ## Effective Arakelov divisors and nef classes -/

section Arakelov

variable {Prime : Type*} {Inf : Type*}

/-- An Arakelov divisor `E = (E_f, E_∞)` is **effective** if every finite
coefficient and every fibre coefficient is `≥ 0`. This is the same
condition as `FaltingsArakelovPositive` on the Deligne branch
(rr/FaltingsRRCorollary.lean), stated on the bare formal divisor group. -/
def ArakelovEffective (E : FormalArakelovDivisor Prime Inf) : Prop :=
  (∀ p, 0 ≤ E.1 p) ∧ ∀ w, 0 ≤ E.2 w

/-- An effective divisor is a sum of nonnegative multiples of prime
divisors plus an effective fibre divisor. -/
theorem arakelovEffective_decompose (E : FormalArakelovDivisor Prime Inf) :
    E = (∑ p ∈ E.1.support, (E.1 p).toNat • finitePrime Prime Inf p) +
        includeInfinite Prime Inf E.2 ∨ ¬ ArakelovEffective E := by
  classical
  by_cases hE : ArakelovEffective E
  · left
    obtain ⟨d, r⟩ := E
    have hd : ∀ p, 0 ≤ d p := hE.1
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, finitePrime, includeFinite, includeInfinite,
        Prod.smul_fst, add_zero]
      ext q
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
        Finsupp.single_apply, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with hq
      · exact (Int.toNat_of_nonneg (hd q)).symm
      · simpa using hq
    · simp [finitePrime, includeFinite, includeInfinite, Prod.snd_sum]
  · exact Or.inr hE

/-- **`L` is nef** for a pairing on Arakelov divisors: `L·E ≥ 0` for every
effective `E`. For Zhang's metrized line bundles this is "relatively
semipositive, horizontally semipositive, and of nonnegative degree". -/
def ArakelovNef {K : Type*} [Field K] [NumberField K]
    (I : AdditiveIntersection (FormalArakelovDivisor Prime (NumberField.InfinitePlace K)))
    (L : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) : Prop :=
  ∀ E, ArakelovEffective E → 0 ≤ I.pair L E

/-- **Nefness is checked on generators.** For the constructed infinity
extension `arakelovInfinityExtension finiteI degree` of a finite pairing,
`L` is nef as soon as `L·p ≥ 0` for every prime divisor `p` and
`deg L_f ≥ 0` (which gives `L·F_w = ε_w deg L_f ≥ 0`). -/
theorem arakelovNef_of_generators {K : Type*} [Field K] [NumberField K]
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (L : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hprime : ∀ p, 0 ≤ (arakelovInfinityExtension (K := K) finiteI degree).pair L
      (finitePrime Prime (NumberField.InfinitePlace K) p))
    (hdeg : 0 ≤ degree L.1) :
    ArakelovNef (arakelovInfinityExtension (K := K) finiteI degree) L := by
  classical
  intro E hE
  set I := arakelovInfinityExtension (K := K) finiteI degree
  rcases arakelovEffective_decompose E with hdec | hne
  · rw [hdec, I.add_right, arakelovInfinityExtension_pair_fibre]
    refine add_nonneg ?_ (mul_nonneg hdeg ?_)
    · rw [pair_sum_right]
      exact Finset.sum_nonneg fun p _ => by
        rw [pair_nsmul_right]; exact mul_nonneg (Nat.cast_nonneg _) (hprime p)
    · exact Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hE.2 w)
  · exact absurd hE hne

end Arakelov

/-! ## §9: the algebraic core of Theorem 6.5, integer degrees -/

section Theorem65

variable {D : Type*} [AddCommGroup D] (I : AdditiveIntersection D)
variable {ι : Type*} [Fintype ι]

theorem pair_sum_sum (L : ι → D) :
    I.pair (∑ i, L i) (∑ i, L i) = ∑ i, ∑ j, I.pair (L i) (L j) := by
  rw [pair_sum_left]
  exact Finset.sum_congr rfl fun i _ => pair_sum_right I _ _ _

theorem additive_pairwise_zero_of_sum_square_zero (L : ι → D)
    (hnn : ∀ i j, 0 ≤ I.pair (L i) (L j))
    (h0 : I.pair (∑ i, L i) (∑ i, L i) = 0) (i j : ι) :
    I.pair (L i) (L j) = 0 := by
  rw [pair_sum_sum] at h0
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hnn i j).mp h0 i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).mp hrow j
    (Finset.mem_univ j)

/-- **Zhang, proof of Theorem 6.5, for a `ℤ`-module pairing.** If
`L̄_∞² = 0` with all `L̄ᵢ·L̄ⱼ ≥ 0`, then `(dⱼ L̄ᵢ - dᵢ L̄ⱼ)² = 0` for integer
degrees `d`. -/
theorem additive_sq_sub_eq_zero_of_sum_square_zero (L : ι → D)
    (hnn : ∀ i j, 0 ≤ I.pair (L i) (L j))
    (h0 : I.pair (∑ i, L i) (∑ i, L i) = 0) (d : ι → ℤ) (i j : ι) :
    I.pair (d j • L i - d i • L j) (d j • L i - d i • L j) = 0 := by
  have z := additive_pairwise_zero_of_sum_square_zero I L hnn h0
  rw [I.sub_left, I.sub_right, I.sub_right, pair_zsmul_left, pair_zsmul_left,
    pair_zsmul_left, pair_zsmul_left, pair_zsmul_right, pair_zsmul_right,
    pair_zsmul_right, pair_zsmul_right, z, z, z, z]
  ring

/-- **Zhang, Theorem 6.5 conclusion, for a `ℤ`-module pairing.** -/
theorem additive_sum_square_pos_of_torsion {X : Type*} (L : ι → D)
    (hnn : ∀ i j, 0 ≤ I.pair (L i) (L j)) (S T : Set X)
    (hS : S.Infinite) (hT : T.Finite)
    (h71 : I.pair (∑ i, L i) (∑ i, L i) = 0 → S ⊆ T) :
    0 < I.pair (∑ i, L i) (∑ i, L i) := by
  have hnn' : 0 ≤ I.pair (∑ i, L i) (∑ i, L i) := by
    rw [pair_sum_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  rcases hnn'.lt_or_eq with h | h
  · exact h
  · exact absurd (hT.subset (h71 h.symm)) hS

end Theorem65

end ArithCoh.Zhang
