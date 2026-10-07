import RequestProject.Parshin.PrymFixedModelRealization.TraitComparison
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
The e/f/d arithmetic normalization is instantiated by the actual ring of
integers of a number field.  Its extension-degree formula follows from
mathlib's fundamental ramification/inertia theorem; it is not a scalar
normalization hypothesis.  Integral Cartier pullback is the remaining
geometric input in the adapter below.  Places above 2 are ordinary members
of the same prime set.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators NumberField Classical

namespace ArithCoh.Parshin.PrymFixedModelRealization

open PrymDoubleConic

def rationalPrimeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

theorem rationalPrimeIdeal_ne_bot (p : ℕ) (hp : p.Prime) :
    rationalPrimeIdeal p ≠ ⊥ := by
  simpa [rationalPrimeIdeal, Ideal.span_singleton_eq_bot] using
    (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)

section IntegerRamification

open IsDedekindDomain UniqueFactorizationMonoid

variable {R L : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
  [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L]

/-- Connect the associate-factor count used by the actual adic valuation
with the normalized ideal-factor count used by `ramificationIdx`. -/
theorem heightOne_associateCount_eq (w : HeightOneSpectrum R) (I : Ideal R)
    (hI : I ≠ 0) :
    (Associates.mk w.asIdeal).count (Associates.mk I).factors =
      (normalizedFactors I).count w.asIdeal := by
  classical
  rw [Associates.factors_mk _ hI,
    Associates.count_some (Associates.irreducible_mk.mpr w.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,
    Associates.map_subtype_coe_factors', factors_eq_normalizedFactors,
    ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal R))]

theorem integer_section_order_count (w : HeightOneSpectrum R)
    (a : ℤ) (ha : a ≠ 0) :
    sectionOrder w (integerSection (K := L) a ha) =
      ((normalizedFactors (Ideal.span {(a : R)})).count w.asIdeal : ℤ) := by
  have haR : (a : R) ≠ 0 := by exact_mod_cast ha
  rw [sectionOrder_eq_neg_log, integerSection_val]
  have hcast : (a : L) = algebraMap R L (a : R) := by simp
  rw [hcast, w.valuation_of_algebraMap, w.intValuation_if_neg haR,
    WithZero.log_exp, neg_neg]
  congr 1
  exact heightOne_associateCount_eq w _ (by
    simpa [Ideal.span_singleton_eq_bot] using haR)

/-- The order of the rational prime itself is the actual ramification
index.  No tameness hypothesis, including at two, is used. -/
theorem integer_prime_section_order (w : HeightOneSpectrum R)
    (p : ℕ) (hp : p.Prime) :
    sectionOrder w (integerSection (K := L) (p : ℤ)
      (by exact_mod_cast hp.ne_zero)) =
      (Ideal.ramificationIdx (algebraMap ℤ R) (rationalPrimeIdeal p) w.asIdeal : ℤ) := by
  classical
  have hpR : (p : R) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmap : Ideal.map (algebraMap ℤ R) (rationalPrimeIdeal p) =
      Ideal.span {(p : R)} := by
    simp [rationalPrimeIdeal, Ideal.map_span]
  have hmap0 : Ideal.map (algebraMap ℤ R) (rationalPrimeIdeal p) ≠ ⊥ := by
    rw [hmap]
    simpa [Ideal.span_singleton_eq_bot] using hpR
  rw [integer_section_order_count,
    Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      hmap0 w.isPrime w.ne_bot, hmap]
  simp

/-- Away from the rational prime, an integer has zero order on a trait
lying over that prime.  The zero-order claim is derived from `LiesOver`. -/
theorem integer_section_order_of_not_dvd (w : HeightOneSpectrum R)
    (p : ℕ) [w.asIdeal.LiesOver (rationalPrimeIdeal p)]
    (a : ℤ) (ha : a ≠ 0) (hpa : ¬ (p : ℤ) ∣ a) :
    sectionOrder w (integerSection (K := L) a ha) = 0 := by
  have hamem : (a : R) ∉ w.asIdeal := by
    intro haW
    have haP : a ∈ rationalPrimeIdeal p :=
      (Ideal.mem_of_liesOver w.asIdeal (rationalPrimeIdeal p) a).mpr
        (by simpa using haW)
    exact hpa (Ideal.mem_span_singleton.mp haP)
  rw [sectionOrder_eq_neg_log, integerSection_val]
  have hcast : (a : L) = algebraMap R L (a : R) := by simp
  rw [hcast, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hamem]
  simp

/-- The entire integer ramification law follows from the actual trait
prime, ideal ramification index, and prime-power factorization of the
integer.  Thus `integer_order` need not be an arbitrary numerical input
when the specialization is realized over a number field. -/
theorem integer_section_order_ramification (w : HeightOneSpectrum R)
    (p : ℕ) (hp : p.Prime) [w.asIdeal.LiesOver (rationalPrimeIdeal p)]
    (a : ℤ) (ha : a ≠ 0) :
    sectionOrder w (integerSection (K := L) a ha) =
      (Ideal.ramificationIdx (algebraMap ℤ R) (rationalPrimeIdeal p) w.asIdeal : ℤ) *
        (padicValInt p a : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨b, hb⟩ := padicValInt_dvd (p := p) a
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero] at hb
    exact ha hb
  have hpb : ¬ (p : ℤ) ∣ b := by
    rintro ⟨c, hc⟩
    have hnext : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := by
      refine ⟨c, ?_⟩
      calc
        a = (p : ℤ) ^ padicValInt p a * b := hb
        _ = (p : ℤ) ^ (padicValInt p a + 1) * c := by
          rw [hc, pow_succ]
          ring
    rcases (padicValInt_dvd_iff (p := p) (padicValInt p a + 1) a).mp hnext with hz | hz
    · exact ha hz
    · omega
  have hunit : integerSection (K := L) a ha =
      integerSection (K := L) (p : ℤ) hp0 ^ padicValInt p a *
        integerSection (K := L) b hb0 := by
    ext
    simp only [integerSection_val, Units.val_mul, Units.val_pow_eq_pow_val]
    exact_mod_cast hb
  rw [hunit, sectionOrder_mul, sectionOrder_pow,
    integer_prime_section_order w p hp,
    integer_section_order_of_not_dvd w p b hb0 hpb, add_zero]
  ring

end IntegerRamification

variable (K : Type*) [Field K] [NumberField K]

def numberFieldPlaces (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  primesOverFinset (rationalPrimeIdeal p) (𝓞 K)

def numberFieldRamification (p : ℕ) (w : Ideal (𝓞 K)) : ℕ :=
  Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (rationalPrimeIdeal p) w

def numberFieldResidueDegree (p : ℕ) (w : Ideal (𝓞 K)) : ℕ :=
  Ideal.inertiaDeg (rationalPrimeIdeal p) w

def numberFieldDegree : ℕ := Module.finrank ℚ K

theorem numberFieldDegree_pos : 0 < numberFieldDegree K := by
  exact Module.finrank_pos

/-- The normalized place-mass identity, for every rational prime including
2 and in arbitrary finite number-field extensions. -/
theorem numberField_extension_degree (p : ℕ) (hp : p.Prime) :
    ∑ w ∈ numberFieldPlaces K p,
      numberFieldRamification K p w * numberFieldResidueDegree K p w =
        numberFieldDegree K := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (rationalPrimeIdeal p).IsMaximal := by
    dsimp [rationalPrimeIdeal]
    infer_instance
  exact Ideal.sum_ramification_inertia (𝓞 K) ℚ K
    (rationalPrimeIdeal_ne_bot p hp)

/-- The same actual finite-prime set, indexed by genuine height-one traits. -/
def numberFieldHeightPlaces (p : ℕ) : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := by
  classical
  exact (numberFieldPlaces K p).preimage IsDedekindDomain.HeightOneSpectrum.asIdeal
    (fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)

@[simp] theorem mem_numberFieldHeightPlaces (p : ℕ)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    w ∈ numberFieldHeightPlaces K p ↔ w.asIdeal ∈ numberFieldPlaces K p := by
  classical
  simp [numberFieldHeightPlaces]

theorem numberFieldHeightPlace_liesOver (p : ℕ) (hp : p.Prime)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hw : w ∈ numberFieldHeightPlaces K p) :
    w.asIdeal.LiesOver (rationalPrimeIdeal p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (rationalPrimeIdeal p).IsMaximal := by
    dsimp [rationalPrimeIdeal]
    infer_instance
  exact ((mem_primesOverFinset_iff (rationalPrimeIdeal_ne_bot p hp) (𝓞 K)).mp
    ((mem_numberFieldHeightPlaces K p w).mp hw)).2

/-- Actual finite-place norm, rather than an assigned residue scalar. -/
theorem numberField_place_absNorm (p : ℕ) (hp : p.Prime)
    (w : Ideal (𝓞 K)) (hw : w ∈ numberFieldPlaces K p) :
    Ideal.absNorm w = p ^ numberFieldResidueDegree K p w := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (rationalPrimeIdeal p).IsMaximal := by
    dsimp [rationalPrimeIdeal]
    infer_instance
  letI : w.LiesOver (rationalPrimeIdeal p) :=
    ((mem_primesOverFinset_iff (rationalPrimeIdeal_ne_bot p hp) (𝓞 K)).mp hw).2
  letI : w.LiesOver (Ideal.span {(p : ℤ)}) := by
    change w.LiesOver (rationalPrimeIdeal p)
    infer_instance
  simpa [numberFieldResidueDegree, rationalPrimeIdeal] using
    Ideal.absNorm_eq_pow_inertiaDeg' w hp

theorem numberField_place_logNorm (p : ℕ) (hp : p.Prime)
    (w : Ideal (𝓞 K)) (hw : w ∈ numberFieldPlaces K p) :
    Real.log (Ideal.absNorm w : ℝ) =
      (numberFieldResidueDegree K p w : ℝ) * Real.log (p : ℝ) := by
  rw [numberField_place_absNorm K p hp w hw, Nat.cast_pow, Real.log_pow]

theorem numberField_height_extension_degree (p : ℕ) (hp : p.Prime) :
    ∑ w ∈ numberFieldHeightPlaces K p,
      numberFieldRamification K p w.asIdeal * numberFieldResidueDegree K p w.asIdeal =
        numberFieldDegree K := by
  classical
  rw [← numberField_extension_degree K p hp]
  apply Finset.sum_bij (fun w _ => w.asIdeal)
  · intro w hw
    exact (mem_numberFieldHeightPlaces K p w).mp hw
  · intro w hw v hv h
    exact IsDedekindDomain.HeightOneSpectrum.ext h
  · intro P hP
    letI : Fact p.Prime := ⟨hp⟩
    letI : (rationalPrimeIdeal p).IsMaximal := by
      dsimp [rationalPrimeIdeal]
      infer_instance
    have hOver := (mem_primesOverFinset_iff
      (rationalPrimeIdeal_ne_bot p hp) (𝓞 K)).mp hP
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, hOver.1, Ideal.ne_bot_of_mem_primesOver (rationalPrimeIdeal_ne_bot p hp) hOver⟩
    exact ⟨w, (mem_numberFieldHeightPlaces K p w).mpr hP, rfl⟩
  · intro w hw
    rfl

variable {E V : Type*} [DecidableEq E] [AddCommGroup V] [PartialOrder V]
  [IsOrderedAddMonoid V] (M : FixedComparisonModel E V)

/-- An actual lift to the fixed comparison model supplies Cartier pullbacks.
No e/f/d values or degree identity are fields: they are the number field's
actual primes, ramification indices, residue degrees, and extension degree. -/
structure NumberFieldCartierLift where
  primes : Finset ℕ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  pullback : ℕ → Ideal (𝓞 K) → V →+ ℤ
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ numberFieldPlaces K p, ∀ z,
    0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ numberFieldPlaces K p, ∀ q,
    pullback p w (M.fiber q) =
      if q = p then (numberFieldRamification K p w : ℤ) else 0

namespace NumberFieldCartierLift

variable {K M} (T : NumberFieldCartierLift K M)

def toVerticalTraitRealization : VerticalTraitRealization (F := Ideal (𝓞 K)) M where
  degree := numberFieldDegree K
  degree_pos := numberFieldDegree_pos K
  primes := T.primes
  places := numberFieldPlaces K
  ramification := numberFieldRamification K
  residueDegree := numberFieldResidueDegree K
  pullback := T.pullback
  primes_prime := T.primes_prime
  contains_vertical := T.contains_vertical
  effective_pullback := T.effective_pullback
  pullback_fiber := T.pullback_fiber
  extension_degree := fun p hp => numberField_extension_degree K p (T.primes_prime p hp)

/-- The genuine norm-weighted finite arithmetic degree of the pulled-back
vertical comparison, divided by [K:Q]. -/
def normWeightedVerticalMass (j : ComparisonPair) : ℝ :=
  ∑ p ∈ T.primes,
    (∑ w ∈ numberFieldPlaces K p,
      (T.pullback p w (M.vertical j) : ℝ) * Real.log (Ideal.absNorm w : ℝ)) /
        (numberFieldDegree K : ℝ)

theorem normWeightedVerticalMass_eq (j : ComparisonPair) :
    T.normWeightedVerticalMass j = T.toVerticalTraitRealization.verticalMass j := by
  unfold normWeightedVerticalMass VerticalTraitRealization.verticalMass
    VerticalTraitRealization.normalizedMass toVerticalTraitRealization
  apply Finset.sum_congr rfl
  intro p hp
  have he : (∑ w ∈ numberFieldPlaces K p,
      (T.pullback p w (M.vertical j) : ℝ) * Real.log (Ideal.absNorm w : ℝ)) =
      (∑ w ∈ numberFieldPlaces K p,
        (T.pullback p w (M.vertical j) : ℝ) *
          (numberFieldResidueDegree K p w : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    rw [numberField_place_logNorm K p (T.primes_prime p hp) w hw]
    ring
  rw [he]
  ring

theorem normalized_vertical_error (j : ComparisonPair) :
    |T.toVerticalTraitRealization.verticalMass j| ≤ M.errorConstant j :=
  T.toVerticalTraitRealization.vertical_mass_bound j

theorem normWeighted_vertical_error (j : ComparisonPair) :
    |T.normWeightedVerticalMass j| ≤ M.errorConstant j := by
  rw [T.normWeightedVerticalMass_eq]
  exact T.normalized_vertical_error j

end NumberFieldCartierLift

/-- Complete finite-place producer from an actual number-field lift and
the common line sections.  All numerical ramification and degree fields,
and the integer-section valuation law, are DERIVED from the number field.
Only geometric Cartier pullback and frame-ratio compatibility remain inputs. -/
structure NumberFieldSectionLift (n : ℕ) (hn : 12 ≤ n) where
  primes : Finset ℕ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_horizontal : ∀ j, (horizontalValue j n).natAbs.primeFactors ⊆ primes
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  pullback : ℕ → IsDedekindDomain.HeightOneSpectrum (𝓞 K) → V →+ ℤ
  globalSection : ComparisonPair → Kˣ
  integralFrame : ComparisonPair → ℕ → IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Kˣ
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ numberFieldHeightPlaces K p, ∀ z,
    0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ numberFieldHeightPlaces K p, ∀ q,
    pullback p w (M.fiber q) =
      if q = p then (numberFieldRamification K p w.asIdeal : ℤ) else 0
  ratio_order : ∀ j p, p ∈ primes → ∀ w, w ∈ numberFieldHeightPlaces K p →
    sectionOrder w
      ((globalSection j / integralFrame j p w) / horizontalSection n hn j) =
        pullback p w (M.vertical j)

namespace NumberFieldSectionLift

variable {K M} {n : ℕ} {hn : 12 ≤ n} (T : NumberFieldSectionLift K M n hn)

def toTraitSectionRealization : TraitSectionRealization
    (F := IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (R := 𝓞 K) (K := K) M n hn where
  degree := numberFieldDegree K
  degree_pos := numberFieldDegree_pos K
  primes := T.primes
  places := numberFieldHeightPlaces K
  valuation _ w := w
  ramification p w := numberFieldRamification K p w.asIdeal
  residueDegree p w := numberFieldResidueDegree K p w.asIdeal
  pullback := T.pullback
  globalSection := T.globalSection
  integralFrame := T.integralFrame
  primes_prime := T.primes_prime
  contains_horizontal := T.contains_horizontal
  contains_vertical := T.contains_vertical
  effective_pullback := T.effective_pullback
  pullback_fiber := T.pullback_fiber
  extension_degree := fun p hp => numberField_height_extension_degree K p (T.primes_prime p hp)
  integer_order := by
    intro p hp w hw a ha
    letI : w.asIdeal.LiesOver (rationalPrimeIdeal p) :=
      numberFieldHeightPlace_liesOver K p (T.primes_prime p hp) w hw
    exact integer_section_order_ramification w p (T.primes_prime p hp) a ha
  ratio_order := T.ratio_order

def toSpecialization : M.Specialization n (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  T.toTraitSectionRealization.toSpecialization

theorem mass_comparison (j : ComparisonPair) :
    |T.toSpecialization.mass j - Real.log (|(horizontalValue j n : ℝ)|)| ≤
      M.errorConstant j := T.toTraitSectionRealization.mass_comparison j

end NumberFieldSectionLift

end ArithCoh.Parshin.PrymFixedModelRealization
