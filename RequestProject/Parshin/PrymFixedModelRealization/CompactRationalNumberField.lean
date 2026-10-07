import RequestProject.Parshin.PrymFixedModelRealization.CompactRationalTraits
import RequestProject.Parshin.PrymFixedModelRealization.TraitComparisonNumberField

/-!
The compact rational extension over actual number fields.  The place set,
ramification indices, residue degrees, extension degree, and integer-section
order law are obtained from the ring of integers.  Only geometric Cartier
pullbacks and the actual boundary-section/frame ratio remain supplied.
No Petri section or its order is used, so the Hodge-line closure includes 0.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators NumberField

namespace ArithCoh.Parshin.PrymFixedModelRealization
open PrymDoubleConic IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]
variable {E V : Type*} [DecidableEq E] [AddCommGroup V] [PartialOrder V]
  [IsOrderedAddMonoid V] (M : FixedComparisonModel E V)

/-- An actual lift of a rational specialization and its stable-boundary
section.  Numerical normalization and integer order are not fields. -/
structure RationalNumberFieldSectionLift (u v : ℤ)
    (hN : boundaryHomogeneousIntegerValue u v ≠ 0) where
  primitive : Nat.Coprime u.natAbs v.natAbs
  primes : Finset ℕ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_horizontal : (boundaryHomogeneousIntegerValue u v).natAbs.primeFactors ⊆ primes
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  pullback : ℕ → HeightOneSpectrum (𝓞 K) → V →+ ℤ
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ numberFieldHeightPlaces K p, ∀ z,
    0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ numberFieldHeightPlaces K p, ∀ q,
    pullback p w (M.fiber q) =
      if q = p then (numberFieldRamification K p w.asIdeal : ℤ) else 0
  globalSection : Kˣ
  integralFrame : ℕ → HeightOneSpectrum (𝓞 K) → Kˣ
  ratio_order : ∀ p ∈ primes, ∀ w ∈ numberFieldHeightPlaces K p,
    sectionOrder w
      ((globalSection / integralFrame p w) /
        integerSection (K := K) (boundaryHomogeneousIntegerValue u v) hN) =
        pullback p w (M.vertical .boundary)

namespace RationalNumberFieldSectionLift
variable {K M} {u v : ℤ} {hN : boundaryHomogeneousIntegerValue u v ≠ 0}
  (T : RationalNumberFieldSectionLift K M u v hN)

/-- Actual number-field places instantiate the geometric trait producer. -/
def toVerticalTraitRealization :
    VerticalTraitRealization (F := HeightOneSpectrum (𝓞 K)) M where
  degree := numberFieldDegree K
  degree_pos := numberFieldDegree_pos K
  primes := T.primes
  places := numberFieldHeightPlaces K
  ramification := fun p w => numberFieldRamification K p w.asIdeal
  residueDegree := fun p w => numberFieldResidueDegree K p w.asIdeal
  pullback := T.pullback
  primes_prime := T.primes_prime
  contains_vertical := T.contains_vertical
  effective_pullback := T.effective_pullback
  pullback_fiber := T.pullback_fiber
  extension_degree := fun p hp =>
    numberField_height_extension_degree K p (T.primes_prime p hp)

/-- The boundary section's integer order follows from its genuine
height-one prime and ideal ramification index, including primes above 2. -/
def toRationalBoundarySection :
    RationalBoundarySection (R := 𝓞 K) (K := K)
      T.toVerticalTraitRealization u v hN where
  primitive := T.primitive
  valuation := fun _ w => w
  globalSection := T.globalSection
  integralFrame := T.integralFrame
  contains_horizontal := T.contains_horizontal
  integer_order := by
    intro p hp w hw
    letI : w.asIdeal.LiesOver (rationalPrimeIdeal p) :=
      numberFieldHeightPlace_liesOver K p (T.primes_prime p hp) w hw
    exact integer_section_order_ramification w p (T.primes_prime p hp)
      (boundaryHomogeneousIntegerValue u v) hN
  ratio_order := T.ratio_order

def boundaryMass : ℝ := T.toRationalBoundarySection.mass

theorem boundary_mass_comparison :
    |T.boundaryMass - Real.log (|boundaryHomogeneousValue (u : ℝ) (v : ℝ)|)| ≤
      M.errorConstant .boundary :=
  T.toRationalBoundarySection.mass_comparison

theorem hodge_vertical_mass_bound :
    |T.toVerticalTraitRealization.verticalMass .hodge| ≤ M.errorConstant .hodge :=
  T.toVerticalTraitRealization.vertical_mass_bound .hodge

/-- Compatibility at every genuine finite place. These are exact geometric
Cartier pullback and section-ratio laws, not numerical support or degree
estimates. Their realization from the global model remains a geometric input. -/
structure GlobalBoundaryTraitCompatibility where
  effective_pullback : ∀ p, p.Prime → ∀ w ∈ numberFieldHeightPlaces K p, ∀ z,
    0 ≤ z → 0 ≤ T.pullback p w z
  pullback_fiber : ∀ p, p.Prime → ∀ w ∈ numberFieldHeightPlaces K p, ∀ q,
    T.pullback p w (M.fiber q) =
      if q = p then (numberFieldRamification K p w.asIdeal : ℤ) else 0
  ratio_order : ∀ p, p.Prime → ∀ w ∈ numberFieldHeightPlaces K p,
    sectionOrder w
      ((T.globalSection / T.integralFrame p w) /
        integerSection (K := K) (boundaryHomogeneousIntegerValue u v) hN) =
        T.pullback p w (M.vertical .boundary)

/-- Normal effectivity and the fixed finite Weil support force zero
Cartier pullback at every omitted prime. No vanishing premise is supplied. -/
theorem vertical_pullback_zero_outside (G : GlobalBoundaryTraitCompatibility T)
    (j : ComparisonPair) (p : ℕ) (hp : p.Prime) (hnot : p ∉ T.primes)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ numberFieldHeightPlaces K p) :
    T.pullback p w (M.vertical j) = 0 := by
  have hsupport : p ∉ AllPrime.primeSupport (M.coefficient j) M.prime := by
    exact fun h => hnot (T.contains_vertical j h)
  have hb := AllPrime.trait_bound M.order M.prime M.multiplicity M.fiber
    (M.coefficient j) (M.coefficient_eq j) M.multiplicity_pos M.fiber_order
    M.normal_effective (T.pullback p w)
    (fun z hz => G.effective_pullback p hp w hw z hz) p
    (numberFieldRamification K p w.asIdeal) (G.pullback_fiber p hp w hw)
  rw [AllPrime.fiberCost_zero hsupport] at hb
  exact abs_eq_zero.mp (le_antisymm (by simpa using hb) (abs_nonneg _))

/-- Exact global section/frame compatibility proves the actual boundary
order vanishes at every omitted number-field place. -/
theorem omitted_boundary_order_zero (G : GlobalBoundaryTraitCompatibility T)
    (p : ℕ) (hp : p.Prime) (hnot : p ∉ T.primes)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ numberFieldHeightPlaces K p) :
    sectionOrder w (T.globalSection / T.integralFrame p w) = 0 := by
  letI : w.asIdeal.LiesOver (rationalPrimeIdeal p) :=
    numberFieldHeightPlace_liesOver K p hp w hw
  have hndvd : ¬ (p : ℤ) ∣ boundaryHomogeneousIntegerValue u v := by
    intro hdvd
    exact hnot (T.contains_horizontal (hp.mem_primeFactors
      (Int.natCast_dvd.mp hdvd) (Int.natAbs_ne_zero.mpr hN)))
  have h := sectionOrder_from_ratio w (T.globalSection / T.integralFrame p w)
    (integerSection (K := K) (boundaryHomogeneousIntegerValue u v) hN)
  rw [integer_section_order_of_not_dvd w p (boundaryHomogeneousIntegerValue u v)
    hN hndvd, G.ratio_order p hp w hw,
    T.vertical_pullback_zero_outside G .boundary p hp hnot w hw, zero_add] at h
  exact h

/-- Genuine boundary order on all prime/trait indices, totalized by zero
on indices that are not a place over a rational prime. -/
def actualBoundaryOrder (i : Σ _ : ℕ, HeightOneSpectrum (𝓞 K)) : ℤ := by
  classical
  exact if i.1.Prime ∧ i.2 ∈ numberFieldHeightPlaces K i.1 then
    sectionOrder i.2 (T.globalSection / T.integralFrame i.1 i.2) else 0

namespace GlobalBoundaryTraitCompatibility
variable {T} (G : GlobalBoundaryTraitCompatibility T)

/-- The actual all-place order function is finitely supported, as a
deduction from global Cartier compatibility and the fixed finite support. -/
def actualBoundaryOrders : (Σ _ : ℕ, HeightOneSpectrum (𝓞 K)) →₀ ℤ := by
  classical
  exact Finsupp.onFinset (T.primes.sigma (numberFieldHeightPlaces K))
    T.actualBoundaryOrder (by
      intro i hi
      have hv : i.1.Prime ∧ i.2 ∈ numberFieldHeightPlaces K i.1 := by
        by_contra hn
        exact hi (by simp only [actualBoundaryOrder, if_neg hn])
      have hp : i.1 ∈ T.primes := by
        by_contra hn
        have hz := T.omitted_boundary_order_zero G i.1 hv.1 hn i.2 hv.2
        exact hi (by simp only [actualBoundaryOrder, if_pos hv, hz])
      exact Finset.mem_sigma.mpr ⟨hp,hv.2⟩)

@[simp] theorem actualBoundaryOrders_apply (i : Σ _ : ℕ, HeightOneSpectrum (𝓞 K)) :
    G.actualBoundaryOrders i = T.actualBoundaryOrder i := by
  classical
  rfl

def fullBoundaryMass : ℝ := G.actualBoundaryOrders.sum (fun i a =>
  ((a : ℝ) * (numberFieldResidueDegree K i.1 i.2.asIdeal : ℝ) /
    (numberFieldDegree K : ℝ)) * Real.log i.1)

/-- The selected-prime mass equals the finitely supported actual all-place
sum. Vanishing of omitted place orders was proved above, not assumed. -/
theorem fullBoundaryMass_eq_boundaryMass : G.fullBoundaryMass = T.boundaryMass := by
  classical
  unfold fullBoundaryMass actualBoundaryOrders
  rw [Finsupp.onFinset_sum _ (by intro i; simp), Finset.sum_sigma]
  change (∑ p ∈ T.primes, ∑ w ∈ numberFieldHeightPlaces K p,
      ((T.actualBoundaryOrder ⟨p,w⟩ : ℝ) *
        (numberFieldResidueDegree K p w.asIdeal : ℝ) / (numberFieldDegree K : ℝ)) *
        Real.log p) =
    ∑ p ∈ T.primes,
      ((∑ w ∈ numberFieldHeightPlaces K p,
        (sectionOrder w (T.globalSection / T.integralFrame p w) : ℝ) *
          (numberFieldResidueDegree K p w.asIdeal : ℝ)) /
        (numberFieldDegree K : ℝ)) * Real.log p
  apply Finset.sum_congr rfl
  intro p hp
  calc
    _ = ∑ w ∈ numberFieldHeightPlaces K p,
        (((sectionOrder w (T.globalSection / T.integralFrame p w) : ℝ) *
          (numberFieldResidueDegree K p w.asIdeal : ℝ)) /
          (numberFieldDegree K : ℝ)) * Real.log p := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [actualBoundaryOrder, T.primes_prime p hp, hw]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div]

theorem full_boundary_mass_comparison :
    |G.fullBoundaryMass - Real.log (|boundaryHomogeneousValue (u : ℝ) (v : ℝ)|)| ≤
      M.errorConstant .boundary := by
  rw [G.fullBoundaryMass_eq_boundaryMass]
  exact T.boundary_mass_comparison

end GlobalBoundaryTraitCompatibility

end RationalNumberFieldSectionLift

/-- In the final compact closure all finite-place estimates, integer-order
laws, and e/f/d normalization have been derived from the actual number field
and geometric Cartier data.  The hypotheses here are exact metric-degree
and arithmetic Noether identities, not any of the resulting estimates. -/
theorem compact_rational_numberField_noether_closure (C : CompactSmoothDirections)
    (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio C.carrier)
    (hPositive : ∀ z ∈ C.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta C.carrier) (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (u v : ℤ)
      (hN : boundaryHomogeneousIntegerValue u v ≠ 0)
      (T : RationalNumberFieldSectionLift K M u v hN) (height W : ℝ),
      unitRepresentative (u : ℝ) (v : ℝ) ∈ C.carrier →
      (height = T.toVerticalTraitRealization.verticalMass .hodge -
        Real.log (comparedPrimitiveNorm 3 ratio (u : ℝ) (v : ℝ))) →
      (12*height = W + T.boundaryMass +
        delta (unitRepresentative (u : ℝ) (v : ℝ)) + constant) →
      |height-3*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CH ∧
      |T.boundaryMass-26*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CD ∧
      |W-10*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CW ∧
      |W-(5/13 : ℝ)*T.boundaryMass| ≤ CS := by
  obtain ⟨CH,CD,CW,CS,h⟩ := compact_rational_trait_noether_closure (R := 𝓞 K) (K := K)
    (M := M) C ratio delta hRatio hPositive hDelta constant
  refine ⟨CH,CD,CW,CS, ?_⟩
  intro u v hN T height W hC hDegree hNoether
  exact h u v T.toVerticalTraitRealization hN T.toRationalBoundarySection
    height W hC hDegree hNoether

/-- A single choice of constants works for all number fields at once.
Consequently rational specializations may use different lifting fields of
unbounded degrees; those degrees cannot enter these constants. -/
theorem compact_rational_all_numberFields_noether_closure (C : CompactSmoothDirections)
    (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio C.carrier)
    (hPositive : ∀ z ∈ C.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta C.carrier) (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (L : Type*) [Field L] [NumberField L] (u v : ℤ)
      (hN : boundaryHomogeneousIntegerValue u v ≠ 0)
      (T : RationalNumberFieldSectionLift L M u v hN) (height W : ℝ),
      unitRepresentative (u : ℝ) (v : ℝ) ∈ C.carrier →
      (height = T.toVerticalTraitRealization.verticalMass .hodge -
        Real.log (comparedPrimitiveNorm 3 ratio (u : ℝ) (v : ℝ))) →
      (12*height = W + T.boundaryMass +
        delta (unitRepresentative (u : ℝ) (v : ℝ)) + constant) →
      |height-3*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CH ∧
      |T.boundaryMass-26*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CD ∧
      |W-10*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CW ∧
      |W-(5/13 : ℝ)*T.boundaryMass| ≤ CS := by
  obtain ⟨CH,CD,CW,CS,h⟩ := compact_rational_noether_closure C ratio delta
    hRatio hPositive hDelta constant (M.errorConstant .hodge) (M.errorConstant .boundary)
  refine ⟨CH,CD,CW,CS, ?_⟩
  intro L _ _ u v hN T height W hC hDegree hNoether
  have hρ := primitive_radialLength_pos T.primitive
  have hEq : height = comparedPrimitiveHeight
      (T.toVerticalTraitRealization.verticalMass .hodge) ratio (u : ℝ) (v : ℝ) := hDegree
  rw [hEq] at hNoether ⊢
  exact h (u : ℝ) (v : ℝ) (T.toVerticalTraitRealization.verticalMass .hodge)
    T.boundaryMass W hρ hC T.hodge_vertical_mass_bound T.boundary_mass_comparison hNoether

/-- The sharp limiting ratio permits a different number field for each
rational specialization.  The constants are shared by the preceding theorem;
no bound on the degrees of those fields is required. -/
theorem compact_rational_varying_numberFields_ratio_limit
    {A : Type*} {l : Filter A} (C : CompactSmoothDirections)
    (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio C.carrier)
    (hPositive : ∀ z ∈ C.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta C.carrier) (constant : ℝ)
    (L : A → Type*) [∀ a, Field (L a)] [∀ a, NumberField (L a)]
    (u v : A → ℤ) (hN : ∀ a, boundaryHomogeneousIntegerValue (u a) (v a) ≠ 0)
    (T : ∀ a, RationalNumberFieldSectionLift (L a) M (u a) (v a) (hN a))
    (height W : A → ℝ)
    (hL : Filter.Tendsto (fun a => fubiniStudyHeight (u a : ℝ) (v a : ℝ)) l Filter.atTop)
    (hC : ∀ a, unitRepresentative (u a : ℝ) (v a : ℝ) ∈ C.carrier)
    (hDegree : ∀ a, height a = (T a).toVerticalTraitRealization.verticalMass .hodge -
      Real.log (comparedPrimitiveNorm 3 ratio (u a : ℝ) (v a : ℝ)))
    (hNoether : ∀ a, 12*height a = W a + (T a).boundaryMass +
      delta (unitRepresentative (u a : ℝ) (v a : ℝ)) + constant) :
    Filter.Tendsto (fun a => W a/(T a).boundaryMass) l (nhds (5/13 : ℝ)) := by
  obtain ⟨CH,CD,CW,CS,h⟩ := compact_rational_all_numberFields_noether_closure
    M C ratio delta hRatio hPositive hDelta constant
  apply fixed_family_ratio_limit hL
  · intro a
    exact (h (L a) (u a) (v a) (hN a) (T a) (height a) (W a)
      (hC a) (hDegree a) (hNoether a)).2.2.1
  · intro a
    exact (h (L a) (u a) (v a) (hN a) (T a) (height a) (W a)
      (hC a) (hDegree a) (hNoether a)).2.1

end ArithCoh.Parshin.PrymFixedModelRealization
