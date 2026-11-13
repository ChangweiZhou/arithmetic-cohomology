import RequestProject.Deligne.FRR.OrderNormQuotient
import RequestProject.Deligne.FRR.PrimeFactorLengthFinite
import RequestProject.Deligne.FRR.DVRRingOrd
import RequestProject.Deligne.FRR.LocalLengthCard
import RequestProject.Deligne.FRR.LocalLengthStalk
import FaltingsCanonicalCartierKrull

/-! # M5b, finite norm formula: commutative algebra

Pure algebra used by `rr/FaltingsArakelovPrincipalNormFormula*.lean`:
* `normFormula_ord_sub_eq_of_cross`: in a domain, `a'β' = b'α'` with finite orders gives
  `ord a' − ord b' = ord α' − ord β'` (`Ring.ord`, `toNat`);
* `normFormula_cross_of_div`: equality of quotients under an injective map to a field;
* `normFormula_length_quot_sup_span_eq_ord`: for a surjection `φ : O → O'`,
  `ℓ_O(O/(ker φ + (α))) = ord_{O'}(φ α)`;
* `normFormula_one_le_ord_of_mem`: a nonunit of a local ring has order `≥ 1`;
* `normFormula_ordFun_eq_sub`: in a DVR, the normalized order of `α/β` is `ord α − ord β`;
* `normFormula_localLength_eq_ord` and `normFormula_localLength_eq_zero_of_not_mem`;
* `normFormula_maximal_superset_finite`: finitely many maximal ideals contain `I` if `A/I` is
  finite.
-/
noncomputable section
set_option autoImplicit false
open IsLocalRing ArithCoh.Deligne.FRR

namespace ArithCoh.Faltings.RR

/-- Cross-multiplication of orders in a domain. -/
theorem normFormula_ord_sub_eq_of_cross {O : Type*} [CommRing O] [IsDomain O] {a b α β : O}
    (hb : b ≠ 0) (hβ : β ≠ 0) (h : a * β = b * α)
    (ha' : Ring.ord O a ≠ ⊤) (hb' : Ring.ord O b ≠ ⊤) (hα' : Ring.ord O α ≠ ⊤)
    (hβ' : Ring.ord O β ≠ ⊤) :
    ((Ring.ord O a).toNat : ℤ) - (Ring.ord O b).toNat =
      ((Ring.ord O α).toNat : ℤ) - (Ring.ord O β).toNat := by
  have h1 := Ring.ord_mul O (a := a) (mem_nonZeroDivisors_of_ne_zero hβ)
  have h2 := Ring.ord_mul O (a := α) (mem_nonZeroDivisors_of_ne_zero hb)
  rw [h, mul_comm b α, h2] at h1
  have h3 := congrArg ENat.toNat h1
  rw [ENat.toNat_add hα' hb', ENat.toNat_add ha' hβ'] at h3
  omega

/-- Equal quotients under an injective map to a field give a cross relation. -/
theorem normFormula_cross_of_div {O L : Type*} [CommRing O] [Field L] (Φ : O →+* L)
    (hΦ : Function.Injective Φ) {a b α β : O} (hb : Φ b ≠ 0) (hβ : Φ β ≠ 0)
    (h : Φ a / Φ b = Φ α / Φ β) : a * β = b * α := by
  apply hΦ
  rw [map_mul, map_mul]
  rw [div_eq_div_iff hb hβ] at h
  rw [h, mul_comm]

/-- `ℓ_O(O/(ker φ + (α))) = ord_{O'}(φ α)` for a surjection `φ : O → O'`. -/
theorem normFormula_length_quot_sup_span_eq_ord {O O' : Type*} [CommRing O] [CommRing O']
    (φ : O →+* O') (hφ : Function.Surjective φ) (α : O) :
    Module.length O (O ⧸ (RingHom.ker φ ⊔ Ideal.span {α})) = Ring.ord O' (φ α) := by
  rw [length_quot_sup_span_eq_ord]
  have h := ring_ord_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)
    (Ideal.Quotient.mk (RingHom.ker φ) α)
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk] at h
  exact h.symm

/-- A nonunit of a local ring has order at least one. -/
theorem normFormula_one_le_ord_of_mem {R : Type*} [CommRing R] [IsLocalRing R] {r : R}
    (hr : r ∈ maximalIdeal R) : 1 ≤ Ring.ord R r := by
  unfold Ring.ord
  have hne : Ideal.span {r} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal r).mp hr
  haveI : Nontrivial (R ⧸ Ideal.span {r}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr inferInstance)

/-- In a DVR, the normalized order of `α/β` is `ord α − ord β`. -/
theorem normFormula_ordFun_eq_sub {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (f : Kˣ) {α β : R} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hf : (f : K) * algebraMap R K β = algebraMap R K α) :
    ArithCoh.Faltings.CanonicalCartier.frrCanonicalOrdFun R f =
      ((Ring.ord R α).toNat : ℤ) - (Ring.ord R β).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨u, hu⟩ := exists_eq_unit_mul_pow_ring_ord hϖ hα
  obtain ⟨v, hv⟩ := exists_eq_unit_mul_pow_ring_ord hϖ hβ
  generalize (Ring.ord R α).toNat = n at hu ⊢
  generalize (Ring.ord R β).toNat = k at hv ⊢
  have hϖ0 : algebraMap R K ϖ ≠ 0 :=
    ArithCoh.Faltings.CanonicalCartier.frrCanonical_alg_ne_zero hϖ
  have hβK : algebraMap R K β ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hβ)
  apply ArithCoh.Faltings.CanonicalCartier.frrCanonicalOrdFun_eq f hϖ (u * v⁻¹)
  have hvK : algebraMap R K (v : R) ≠ 0 := by
    intro h0
    rw [hv, map_mul, h0, zero_mul] at hβK
    exact hβK rfl
  have hf' : (f : K) = algebraMap R K α / algebraMap R K β := by
    rw [eq_div_iff hβK, hf]
  rw [hf', hu, hv, map_mul, map_mul, map_pow, map_pow, Units.val_mul, map_mul,
    zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast]
  have hinv : algebraMap R K ((v⁻¹ : Rˣ) : R) = (algebraMap R K (v : R))⁻¹ :=
    map_units_inv (algebraMap R K) v
  rw [hinv]
  field_simp

/-- Local lengths of `A/(a)` are orders in any localization at the prime. -/
theorem normFormula_localLength_eq_ord {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime]
    (A' : Type*) [CommRing A'] [Algebra A A'] [IsLocalization.AtPrime A' m] (a : A) :
    localLength m (A ⧸ Ideal.span {a}) = Ring.ord A' (algebraMap A A' a) := by
  rw [← length_quotient_map_eq_localLength m A' (Ideal.span {a}), Ideal.map_span,
    Set.image_singleton]
  rfl

/-- `ℓ_{A_m}((A/(a))_m) = 0` when `a ∉ m`. -/
theorem normFormula_localLength_eq_zero_of_not_mem {A : Type*} [CommRing A] (m : Ideal A)
    [m.IsPrime] {a : A} (ha : a ∉ m) : localLength m (A ⧸ Ideal.span {a}) = 0 := by
  rw [localLength, Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro x
  refine ⟨a, ha, ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)

/-- Finitely many maximal ideals contain `I` when `A/I` is finite. -/
theorem normFormula_maximal_superset_finite {A : Type*} [CommRing A] (I : Ideal A)
    [Finite (A ⧸ I)] : {m : MaximalSpectrum A | I ≤ m.asIdeal}.Finite := by
  have hinj : Set.InjOn (fun m : MaximalSpectrum A => m.asIdeal.map (Ideal.Quotient.mk I))
      {m : MaximalSpectrum A | I ≤ m.asIdeal} := by
    intro m hm m' hm' h
    have h' := congrArg (Ideal.comap (Ideal.Quotient.mk I)) h
    simp only at h'
    rw [Ideal.comap_map_mk hm, Ideal.comap_map_mk hm'] at h'
    exact MaximalSpectrum.ext h'
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

section Sign
variable {O : Type*} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O]

/-- In a UFD, a height-one prime containing `α` misses every `β` coprime to `α`. -/
theorem normFormula_not_mem_of_relPrime (Q : Ideal O) [Q.IsPrime] (hQ : Q.height = 1)
    {α β : O} (hα : α ≠ 0) (hrel : IsRelPrime α β) (hαQ : α ∈ Q) : β ∉ Q := by
  intro hβQ
  have hQ0 : Q ≠ ⊥ := fun h => hα (by rw [h] at hαQ; exact (Submodule.mem_bot O).mp hαQ)
  obtain ⟨π, hπQ, hπ⟩ := (inferInstance : Q.IsPrime).exists_mem_prime_of_ne_bot hQ0
  have hspan := span_eq_of_prime_mem_height_one Q hQ hπ hπQ
  rw [← hspan] at hαQ hβQ
  exact hπ.not_unit (hrel (Ideal.mem_span_singleton.mp hαQ) (Ideal.mem_span_singleton.mp hβQ))

/-- **Sign of the order of a reduced fraction** at a height-one prime through the numerator. -/
theorem normFormula_ord_pos_of_mem (Q : Ideal O) [Q.IsPrime] (hQ : Q.height = 1)
    {α β : O} (hα : α ≠ 0) (hrel : IsRelPrime α β) (hαQ : α ∈ Q) :
    0 < ((Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) α)).toNat : ℤ) -
      (Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) β)).toNat := by
  rw [ring_ord_atPrime_of_not_mem Q (normFormula_not_mem_of_relPrime Q hQ hα hrel hαQ)]
  have h1 : 1 ≤ Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) α) :=
    normFormula_one_le_ord_of_mem
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q α).mpr hαQ)
  have htop := ring_ord_atPrime_ne_top Q hQ hα
  have h2 : 1 ≤ (Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) α)).toNat := by
    have := ENat.toNat_le_toNat h1 htop
    simpa using this
  simp only [ENat.toNat_zero, Nat.cast_zero, sub_zero]
  exact_mod_cast h2

theorem normFormula_ord_neg_of_mem (Q : Ideal O) [Q.IsPrime] (hQ : Q.height = 1)
    {α β : O} (hβ : β ≠ 0) (hrel : IsRelPrime α β) (hβQ : β ∈ Q) :
    ((Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) α)).toNat : ℤ) -
      (Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) β)).toNat < 0 := by
  have := normFormula_ord_pos_of_mem Q hQ hβ hrel.symm hβQ
  linarith

end Sign

end ArithCoh.Faltings.RR
