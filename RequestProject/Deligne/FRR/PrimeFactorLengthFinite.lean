import RequestProject.Deligne.FRR.PrimeFactorLength
import RequestProject.Deligne.Noether.LengthResidue
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.KrullDimension.Zero


/-! # FRR M5b, R3 (worker wF2): finiteness and the integer form for `f|_p = a/b`

`O` a Noetherian local domain of dimension `≤ 2` (the stalk `𝒪_{X,x}`), `P ≠ ⊥` prime (`I_p`).
* `length_quot_sup_span_ne_top`: `ℓ_O(O/(P + (g))) < ∞` for `g ∉ P`;
* `length_quot_sup_span_toNat_eq_sum`: R3 with `toNat` lengths (FRR's intersection uses `.toNat`);
* **`length_quot_sup_span_sub_eq_sum_of_heightOne_principal`**: if height-one primes of `O` are
  principal, then for `a, b ≠ 0` outside `P`,
  `ℓ(O/(P+(a))) − ℓ(O/(P+(b))) = Σ_{Q ∈ S} (ord_Q a − ord_Q b) · ℓ(O/(P + Q))`.
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.FRR
variable {O : Type*} [CommRing O] [IsDomain O]


/-- In a local domain of dimension `≤ 2`, a prime containing a nonzero prime `P` and an element
outside `P` is the maximal ideal. -/
theorem eq_maximalIdeal_of_two_steps [IsLocalRing O] (hdim : ringKrullDim O ≤ 2)
    (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥) (J : Ideal O) [J.IsPrime] (hPJ : P < J) :
    J = maximalIdeal O := by
  by_contra hJ
  have hJm : J < maximalIdeal O := lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hJ
  have h1 := one_le_height_of_isPrime_ne_bot P hP
  have h2 := Ideal.primeHeight_add_one_le_of_lt hPJ
  have h3 := Ideal.primeHeight_add_one_le_of_lt hJm
  have h4 := Ideal.height_le_ringKrullDim_of_ne_top (maximalIdeal.isMaximal O).ne_top
  rw [Ideal.height_eq_primeHeight] at h1 h4
  have h5 : (3 : ℕ∞) ≤ (maximalIdeal O).primeHeight := by
    calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
      _ ≤ P.primeHeight + 1 + 1 := by gcongr
      _ ≤ J.primeHeight + 1 := by gcongr
      _ ≤ _ := h3
  have h6 : ((maximalIdeal O).primeHeight : WithBot ℕ∞) ≤ 2 := h4.trans hdim
  have h7 : (maximalIdeal O).primeHeight ≤ 2 := WithBot.coe_le_coe.mp
    (h6.trans_eq (show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl))
  have : (3 : ℕ∞) ≤ 2 := h5.trans h7
  exact absurd this (by norm_num)

/-- **Finiteness of the local intersection length.** In a Noetherian local domain of dimension
`≤ 2`, for a nonzero prime `P` and `g ∉ P`, `ℓ_O(O/(P + (g))) < ∞`. -/
theorem length_quot_sup_span_ne_top [IsNoetherianRing O] [IsLocalRing O]
    (hdim : ringKrullDim O ≤ 2) (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥) {g : O} (hgP : g ∉ P) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {g})) ≠ ⊤ := by
  set I : Ideal O := P ⊔ Ideal.span {g}
  haveI : Ring.KrullDimLE 0 (O ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I' hI'
    let J : Ideal O := I'.comap (Ideal.Quotient.mk I)
    haveI : J.IsPrime := Ideal.comap_isPrime _ I'
    have hIJ : I ≤ J := fun x hx => by
      change Ideal.Quotient.mk I x ∈ I'
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact I'.zero_mem
    have hPJ : P < J := lt_of_le_of_ne (le_sup_left.trans hIJ) (fun h => hgP (h ▸
      hIJ (le_sup_right (a := P) (Ideal.mem_span_singleton_self g))))
    have hJ := eq_maximalIdeal_of_two_steps hdim P hP J hPJ
    haveI : J.IsMaximal := hJ ▸ maximalIdeal.isMaximal O
    have hmap : J.map (Ideal.Quotient.mk I) = I' :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I'
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (I := J) inferInstance with h | h
    · exact absurd (hmap ▸ h) hI'.ne_top
    · exact hmap ▸ h
  haveI : IsArtinianRing (O ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  rw [ArithCoh.Deligne.Noether.length_restrictScalars_of_surjective (S := O ⧸ I) (O ⧸ I)
    Ideal.Quotient.mk_surjective, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, inferInstance⟩

omit [IsDomain O] in
/-- `toNat` of a finite sum of finite `ℕ∞` values. -/
theorem enat_toNat_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (h : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  calc (∑ i ∈ s, f i).toNat = (((∑ i ∈ s, (f i).toNat : ℕ)) : ℕ∞).toNat := by
        rw [Nat.cast_sum]
        exact congrArg ENat.toNat
          (Finset.sum_congr rfl fun i hi => (ENat.coe_toNat (h i hi)).symm)
    _ = _ := ENat.toNat_coe _

section Factorial
variable [UniqueFactorizationMonoid O]

/-- `ord_Q(g) < ∞` for `g ≠ 0` in a UFD. -/
theorem ring_ord_atPrime_ne_top (Q : Ideal O) [Q.IsPrime] (hQ : Q.height = 1) {g : O}
    (hg : g ≠ 0) :
    Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) g) ≠ ⊤ := by
  classical
  rw [ring_ord_atPrime_eq_count Q hQ hg]
  exact ENat.coe_ne_top _

/-- **R3 in `ℕ`.** `ℓ(O/(P + (g))) = Σ_{Q ∈ S} ord_Q(g) · ℓ(O/(P + Q))` with `toNat` lengths. -/
theorem length_quot_sup_span_toNat_eq_sum [IsNoetherianRing O] [IsLocalRing O]
    (hdim : ringKrullDim O ≤ 2) (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥) {g : O} (hg : g ≠ 0)
    (hgP : g ∉ P) (S : Finset (HeightOnePrime O))
    (hS : ∀ Q : HeightOnePrime O, g ∈ Q.1 → Q ∈ S) :
    (Module.length O (O ⧸ (P ⊔ Ideal.span {g}))).toNat =
      ∑ Q ∈ S, (haveI := Q.2.1
        Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) g)).toNat *
        (Module.length O (O ⧸ (P ⊔ Q.1))).toNat := by
  have hfin := length_quot_sup_span_ne_top hdim P hP hgP
  rw [length_quot_sup_span_eq_sum_ord P hg hgP S hS] at hfin ⊢
  rw [enat_toNat_finset_sum _ _ (fun Q hQ => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (f := fun Q : HeightOnePrime O => (haveI := Q.2.1
      Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) g)) *
        Module.length O (O ⧸ (P ⊔ Q.1))) (fun _ _ => zero_le _) hQ))]
  exact Finset.sum_congr rfl (fun Q _ => ENat.toNat_mul _ _)

/-- **R3 for a quotient `a/b`** (integer form). -/
theorem length_quot_sup_span_sub_eq_sum [IsNoetherianRing O] [IsLocalRing O]
    (hdim : ringKrullDim O ≤ 2) (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥) {a b : O} (ha : a ≠ 0)
    (hb : b ≠ 0) (haP : a ∉ P) (hbP : b ∉ P) (S : Finset (HeightOnePrime O))
    (hSa : ∀ Q : HeightOnePrime O, a ∈ Q.1 → Q ∈ S)
    (hSb : ∀ Q : HeightOnePrime O, b ∈ Q.1 → Q ∈ S) :
    ((Module.length O (O ⧸ (P ⊔ Ideal.span {a}))).toNat : ℤ) -
        ((Module.length O (O ⧸ (P ⊔ Ideal.span {b}))).toNat : ℤ) =
      ∑ Q ∈ S, (((haveI := Q.2.1
          Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) a)).toNat
            : ℤ) - ((haveI := Q.2.1
          Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) b)).toNat
            : ℤ)) * ((Module.length O (O ⧸ (P ⊔ Q.1))).toNat : ℤ) := by
  rw [length_quot_sup_span_toNat_eq_sum hdim P hP ha haP S hSa,
    length_quot_sup_span_toNat_eq_sum hdim P hP hb hbP S hSb]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun Q _ => (sub_mul _ _ _).symm)

end Factorial

/-- **R3, with the UFD property derived** from "height-one primes are principal" (for the regular
stalk `𝒪_{X,x}` of dimension `≤ 2`, FRR's `local_heightOne_principal_of_regular_dim_le_two`). -/
theorem length_quot_sup_span_sub_eq_sum_of_heightOne_principal [IsNoetherianRing O]
    [IsLocalRing O] (hprin : ∀ Q : Ideal O, Q.IsPrime → Q.height = 1 → Submodule.IsPrincipal Q)
    (hdim : ringKrullDim O ≤ 2) (P : Ideal O) [P.IsPrime] (hP : P ≠ ⊥) {a b : O} (ha : a ≠ 0)
    (hb : b ≠ 0) (haP : a ∉ P) (hbP : b ∉ P) (S : Finset (HeightOnePrime O))
    (hSa : ∀ Q : HeightOnePrime O, a ∈ Q.1 → Q ∈ S)
    (hSb : ∀ Q : HeightOnePrime O, b ∈ Q.1 → Q ∈ S) :
    ((Module.length O (O ⧸ (P ⊔ Ideal.span {a}))).toNat : ℤ) -
        ((Module.length O (O ⧸ (P ⊔ Ideal.span {b}))).toNat : ℤ) =
      ∑ Q ∈ S, (((haveI := Q.2.1
          Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) a)).toNat
            : ℤ) - ((haveI := Q.2.1
          Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) b)).toNat
            : ℤ)) * ((Module.length O (O ⧸ (P ⊔ Q.1))).toNat : ℤ) :=
  letI := uniqueFactorizationMonoid_of_heightOne_principal hprin
  length_quot_sup_span_sub_eq_sum hdim P hP ha hb haP hbP S hSa hSb

end ArithCoh.Deligne.FRR
