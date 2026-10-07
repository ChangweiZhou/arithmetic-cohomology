import RequestProject.Parshin.PrymFixedModelRealization.VerticalCartier
import Mathlib.RingTheory.DedekindDomain.SelmerGroup

/-!
Actual nonzero section coordinates and Dedekind trait valuations produce the
local comparison in `PrymDoubleConic.FixedComparisonModel.Specialization`.

One rational section is chosen for each line, before choosing a finite place.
Its coordinates in the integral local frames define the local orders.  The
ratio with the specified horizontal integer section is the pullback of the
fixed rational comparison.  Valuation additivity then proves the exact local
comparison.  No field supplies `local_comparison` or a uniform error bound.

The extension-degree identity, integral Cartier pullback, and compatibility
between a pulled-back Cartier equation and its local fraction are standard
arithmetic/geometric realization inputs.  In particular all places above two
remain present, and neither ramification nor field degree is discarded.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymFixedModelRealization

open PrymDoubleConic IsDedekindDomain

section DedekindTrait

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Mathlib's multiplicative adic valuation has exponent `-ord`; negate its
integer exponent to obtain the usual positive uniformizer order. -/
def sectionOrder (v : HeightOneSpectrum R) (x : Kˣ) : ℤ :=
  -(v.valuationOfNeZero x).toAdd

@[simp] theorem sectionOrder_one (v : HeightOneSpectrum R) :
    sectionOrder v (1 : Kˣ) = 0 := by
  simp [sectionOrder]

theorem sectionOrder_mul (v : HeightOneSpectrum R) (x y : Kˣ) :
    sectionOrder v (x * y) = sectionOrder v x + sectionOrder v y := by
  simp only [sectionOrder, map_mul, toAdd_mul, neg_add]

theorem sectionOrder_inv (v : HeightOneSpectrum R) (x : Kˣ) :
    sectionOrder v x⁻¹ = -sectionOrder v x := by
  simp [sectionOrder, map_inv, toAdd_inv]

theorem sectionOrder_pow (v : HeightOneSpectrum R) (x : Kˣ) (m : ℕ) :
    sectionOrder v (x ^ m) = (m : ℤ) * sectionOrder v x := by
  simp only [sectionOrder, map_pow, toAdd_pow, nsmul_eq_mul]
  ring

theorem sectionOrder_eq_neg_log (v : HeightOneSpectrum R) (x : Kˣ) :
    sectionOrder v x = -WithZero.log (v.valuation K (x : K)) := by
  rw [← HeightOneSpectrum.valuationOfNeZero_eq]
  rfl

theorem sectionOrder_div (v : HeightOneSpectrum R) (x y : Kˣ) :
    sectionOrder v (x / y) = sectionOrder v x - sectionOrder v y := by
  rw [div_eq_mul_inv, sectionOrder_mul, sectionOrder_inv, sub_eq_add_neg]

theorem sectionOrder_nonnegative_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    0 ≤ sectionOrder v x ↔ v.valuation K (x : K) ≤ 1 := by
  rw [← HeightOneSpectrum.valuationOfNeZero_eq]
  change 0 ≤ -(v.valuationOfNeZero x).toAdd ↔
    (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) ≤ 1
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  change 0 ≤ -(v.valuationOfNeZero x).toAdd ↔
    (v.valuationOfNeZero x).toAdd ≤ 0
  omega

/-- On actual Dedekind traits, the complete height-one intersection theorem
is already in mathlib.  Integral local fraction membership follows from
nonnegative orders at ALL finite primes. -/
theorem integral_of_all_sectionOrders_nonnegative (x : Kˣ)
    (hx : ∀ v : HeightOneSpectrum R, 0 ≤ sectionOrder v x) :
    (x : K) ∈ (algebraMap R K).range := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  exact (sectionOrder_nonnegative_iff v x).mp (hx v)

theorem all_sectionOrders_nonnegative_of_integral (x : Kˣ)
    (hx : (x : K) ∈ (algebraMap R K).range) :
    ∀ v : HeightOneSpectrum R, 0 ≤ sectionOrder v x := by
  obtain ⟨r, hr⟩ := hx
  intro v
  apply (sectionOrder_nonnegative_iff v x).mpr
  rw [← hr]
  exact v.valuation_le_one r

theorem integral_iff_all_sectionOrders_nonnegative (x : Kˣ) :
    (x : K) ∈ (algebraMap R K).range ↔
      ∀ v : HeightOneSpectrum R, 0 ≤ sectionOrder v x :=
  ⟨all_sectionOrders_nonnegative_of_integral x,
    integral_of_all_sectionOrders_nonnegative x⟩

/-- Integral frame changes by local units have zero order. -/
theorem sectionOrder_ringUnit (v : HeightOneSpectrum R) (u : Rˣ) :
    sectionOrder v (Units.map (algebraMap R K : R →* K) u) = 0 := by
  simp [sectionOrder, HeightOneSpectrum.valuation_of_unit_eq]

theorem sectionOrder_frame_change (v : HeightOneSpectrum R)
    (s frame : Kˣ) (u : Rˣ) :
    sectionOrder v (s / (frame * Units.map (algebraMap R K : R →* K) u)) =
      sectionOrder v (s / frame) := by
  simp only [sectionOrder_div, sectionOrder_mul, sectionOrder_ringUnit,
    add_zero]

theorem sectionOrder_frame_change_of_order_zero (v : HeightOneSpectrum R)
    (s frame u : Kˣ) (hu : sectionOrder v u = 0) :
    sectionOrder v (s / (frame * u)) = sectionOrder v (s / frame) := by
  simp only [sectionOrder_div, sectionOrder_mul, hu, add_zero]

/-- A section ratio, with the numerator order recovered by additivity. -/
theorem sectionOrder_from_ratio (v : HeightOneSpectrum R) (s horizontal : Kˣ) :
    sectionOrder v s = sectionOrder v horizontal +
      sectionOrder v (s / horizontal) := by
  rw [sectionOrder_div]
  abel

end DedekindTrait

section IntegerSections

variable {K : Type*} [Field K] [CharZero K]

/-- The actual nonzero integer horizontal section in the fraction field. -/
def integerSection (a : ℤ) (ha : a ≠ 0) : Kˣ :=
  Units.mk0 (a : K) (by exact_mod_cast ha)

@[simp] theorem integerSection_val (a : ℤ) (ha : a ≠ 0) :
    (integerSection (K := K) a ha : K) = a := rfl

theorem horizontalValue_nonzero (n : ℕ) (hn : 12 ≤ n) (j : ComparisonPair) :
    horizontalValue j n ≠ 0 := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  cases j with
  | boundary => exact boundaryPolynomial_eval_ne_zero n hn
  | petri => exact hn0
  | hodge => exact pow_ne_zero 3 hn0
  | separating => norm_num [horizontalValue]

def horizontalSection (n : ℕ) (hn : 12 ≤ n) (j : ComparisonPair) : Kˣ :=
  integerSection (horizontalValue j n) (horizontalValue_nonzero n hn j)

@[simp] theorem horizontalSection_val (n : ℕ) (hn : 12 ≤ n)
    (j : ComparisonPair) : (horizontalSection (K := K) n hn j : K) =
      horizontalValue j n := rfl

end IntegerSections

/-! General arithmetic lifts, including rational parameters.  This interface
has no integer-tail parameter, and controls a nonzero homogeneous boundary
section just as it controls an affine polynomial value. -/

section GeneralLift

variable {E V F : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  (M : FixedComparisonModel E V)

structure VerticalTraitRealization where
  degree : ℕ
  degree_pos : 0 < degree
  primes : Finset ℕ
  places : ℕ → Finset F
  ramification : ℕ → F → ℕ
  residueDegree : ℕ → F → ℕ
  pullback : ℕ → F → V →+ ℤ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ places p, ∀ z,
    0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ places p, ∀ q,
    pullback p w (M.fiber q) = if q = p then (ramification p w : ℤ) else 0
  extension_degree : ∀ p ∈ primes,
    ∑ w ∈ places p, ramification p w * residueDegree p w = degree

namespace VerticalTraitRealization

variable {M} (T : VerticalTraitRealization (F := F) M)

def normalizedMass (localOrder : ℕ → F → ℝ) : ℝ :=
  ∑ p ∈ T.primes,
    ((∑ w ∈ T.places p, localOrder p w * (T.residueDegree p w : ℝ)) /
      (T.degree : ℝ)) * Real.log p

def verticalMass (j : ComparisonPair) : ℝ :=
  T.normalizedMass (fun p w => (T.pullback p w (M.vertical j) : ℝ))

/-- Uniform arithmetic error for a pulled-back vertical Cartier divisor,
with the complete e/f/d normalization.  The error is deduced from the fixed
model coefficients; it is not input by the rational-parameter consumer. -/
theorem vertical_mass_bound (j : ComparisonPair) :
    |T.verticalMass j| ≤ M.errorConstant j := by
  simpa [verticalMass, normalizedMass] using
    (AllPrime.boundary_comparison
      (δ := fun p w => (T.pullback p w (M.vertical j) : ℝ))
      (Δ := T.verticalMass j) M.order M.prime M.multiplicity M.fiber
      (M.vertical j) (M.coefficient j) (M.coefficient_eq j) M.multiplicity_pos
      M.fiber_order M.normal_effective T.primes T.places T.pullback
      T.ramification T.residueDegree T.degree_pos (by norm_num : (1 : ℤ) ≠ 0)
      T.primes_prime (by simp) (T.contains_vertical j) T.effective_pullback
      T.pullback_fiber T.extension_degree
      (fun p hp w hw => by simp) rfl)

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

/-- A general nonzero integer section value, including a homogeneous
polynomial evaluated at a primitive integral pair.  Actual section orders
come from genuine Dedekind valuations, not supplied real numbers. -/
theorem section_mass_comparison (j : ComparisonPair) (N : ℤ) (hN : N ≠ 0)
    (valuation : ℕ → F → HeightOneSpectrum R) (globalSection : Kˣ)
    (integralFrame : ℕ → F → Kˣ)
    (hcontains : N.natAbs.primeFactors ⊆ T.primes)
    (hinteger : ∀ p ∈ T.primes, ∀ w ∈ T.places p,
      sectionOrder (valuation p w) (integerSection (K := K) N hN) =
        (T.ramification p w : ℤ) * (padicValInt p N : ℤ))
    (hratio : ∀ p ∈ T.primes, ∀ w ∈ T.places p,
      sectionOrder (valuation p w)
        ((globalSection / integralFrame p w) / integerSection (K := K) N hN) =
          T.pullback p w (M.vertical j)) :
    |T.normalizedMass (fun p w =>
        (sectionOrder (valuation p w) (globalSection / integralFrame p w) : ℝ)) -
      Real.log (|(N : ℝ)|)| ≤ M.errorConstant j := by
  apply AllPrime.boundary_comparison
    (δ := fun p w =>
      (sectionOrder (valuation p w) (globalSection / integralFrame p w) : ℝ))
    M.order M.prime M.multiplicity M.fiber
    (M.vertical j) (M.coefficient j) (M.coefficient_eq j) M.multiplicity_pos
    M.fiber_order M.normal_effective T.primes T.places T.pullback
    T.ramification T.residueDegree T.degree_pos hN T.primes_prime hcontains
    (T.contains_vertical j) T.effective_pullback T.pullback_fiber
    T.extension_degree
  · intro p hp w hw
    have h := sectionOrder_from_ratio (valuation p w) (globalSection / integralFrame p w)
      (integerSection (K := K) N hN)
    rw [hinteger p hp w hw, hratio p hp w hw] at h
    exact_mod_cast h
  · rfl

end VerticalTraitRealization
end GeneralLift

section Realization

variable {E V F R K : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K]
  (M : FixedComparisonModel E V) (n : ℕ) (hn : 12 ≤ n)

/-- Primitive arithmetic realization data.  The rational section is global;
the place-dependent choices are integral frames.  `ratio_order` is the
Cartier pullback identity for the actual rational section ratio.  The
valuation of integer constants is the standard ramification law. -/
structure TraitSectionRealization where
  degree : ℕ
  degree_pos : 0 < degree
  primes : Finset ℕ
  places : ℕ → Finset F
  valuation : ℕ → F → HeightOneSpectrum R
  ramification : ℕ → F → ℕ
  residueDegree : ℕ → F → ℕ
  pullback : ℕ → F → V →+ ℤ
  globalSection : ComparisonPair → Kˣ
  integralFrame : ComparisonPair → ℕ → F → Kˣ
  primes_prime : ∀ p ∈ primes, p.Prime
  contains_horizontal : ∀ j, (horizontalValue j n).natAbs.primeFactors ⊆ primes
  contains_vertical : ∀ j, AllPrime.primeSupport (M.coefficient j) M.prime ⊆ primes
  effective_pullback : ∀ p ∈ primes, ∀ w ∈ places p, ∀ z,
    0 ≤ z → 0 ≤ pullback p w z
  pullback_fiber : ∀ p ∈ primes, ∀ w ∈ places p, ∀ q,
    pullback p w (M.fiber q) = if q = p then (ramification p w : ℤ) else 0
  extension_degree : ∀ p ∈ primes,
    ∑ w ∈ places p, ramification p w * residueDegree p w = degree
  integer_order : ∀ p ∈ primes, ∀ w ∈ places p, ∀ a : ℤ, ∀ ha : a ≠ 0,
    sectionOrder (valuation p w) (integerSection (K := K) a ha) =
      (ramification p w : ℤ) * (padicValInt p a : ℤ)
  ratio_order : ∀ j p, p ∈ primes → ∀ w, w ∈ places p →
    sectionOrder (valuation p w)
      ((globalSection j / integralFrame j p w) / horizontalSection n hn j) =
        pullback p w (M.vertical j)

namespace TraitSectionRealization

variable {M n hn} (T : TraitSectionRealization (F := F) (R := R) (K := K) M n hn)

def coordinate (j : ComparisonPair) (p : ℕ) (w : F) : Kˣ :=
  T.globalSection j / T.integralFrame j p w

def localOrder (j : ComparisonPair) (p : ℕ) (w : F) : ℝ :=
  (sectionOrder (T.valuation p w) (T.coordinate j p w) : ℝ)

/-- The exact trait comparison is a theorem about the same section's actual
coordinates, not a field in the producer structure. -/
theorem local_comparison (j : ComparisonPair) (p : ℕ) (hp : p ∈ T.primes)
    (w : F) (hw : w ∈ T.places p) :
    T.localOrder j p w = (T.ramification p w : ℝ) *
      (padicValInt p (horizontalValue j n) : ℝ) +
        (T.pullback p w (M.vertical j) : ℝ) := by
  have h := sectionOrder_from_ratio (T.valuation p w)
    (T.coordinate j p w) (horizontalSection (K := K) n hn j)
  have hh := T.integer_order p hp w hw (horizontalValue j n)
    (horizontalValue_nonzero n hn j)
  change sectionOrder (T.valuation p w) (horizontalSection (K := K) n hn j) = _ at hh
  have hr := T.ratio_order j p hp w hw
  change sectionOrder (T.valuation p w)
    (T.coordinate j p w / horizontalSection (K := K) n hn j) = _ at hr
  rw [hh, hr] at h
  unfold localOrder
  exact_mod_cast h

/-- Assemble the old specialization only after proving its local identity. -/
def toSpecialization : M.Specialization n F where
  degree := T.degree
  degree_pos := T.degree_pos
  primes := T.primes
  places := T.places
  pullback := T.pullback
  ramification := T.ramification
  residueDegree := T.residueDegree
  localOrder := T.localOrder
  primes_prime := T.primes_prime
  contains_horizontal := T.contains_horizontal
  contains_vertical := T.contains_vertical
  effective_pullback := T.effective_pullback
  pullback_fiber := T.pullback_fiber
  extension_degree := T.extension_degree
  local_comparison := T.local_comparison

/-- Normalized error bound now comes from the frozen all-place theorem. -/
theorem mass_comparison (j : ComparisonPair) :
    |T.toSpecialization.mass j - Real.log (|(horizontalValue j n : ℝ)|)| ≤
      M.errorConstant j :=
  T.toSpecialization.mass_comparison j (horizontalValue_nonzero n hn j)

theorem petri_comparison :
    |T.toSpecialization.mass .petri - Real.log (n : ℝ)| ≤
      M.errorConstant .petri := T.toSpecialization.petri_comparison hn

theorem hodge_comparison :
    |T.toSpecialization.mass .hodge - 3 * Real.log (n : ℝ)| ≤
      M.errorConstant .hodge := T.toSpecialization.hodge_comparison hn

theorem separating_comparison :
    |T.toSpecialization.mass .separating| ≤ M.errorConstant .separating :=
  T.toSpecialization.separating_comparison

/-- The common section survives a unit change of an integral local frame. -/
theorem localOrder_integral_frame_change (j : ComparisonPair) (p : ℕ)
    (w : F) (u : Rˣ) :
    (sectionOrder (T.valuation p w)
      (T.globalSection j / (T.integralFrame j p w *
        Units.map (algebraMap R K : R →* K) u)) : ℝ) = T.localOrder j p w := by
  rw [sectionOrder_frame_change]
  rfl

/-- The literal determinant index has its separating correction.  This
theorem does not identify Petri with the hyperelliptic contribution. -/
def hyperellipticMass : ℝ :=
  T.toSpecialization.mass .petri - 2 * T.toSpecialization.mass .separating

theorem hyperelliptic_comparison :
    |T.hyperellipticMass - Real.log (n : ℝ)| ≤
      M.errorConstant .petri + 2 * M.errorConstant .separating := by
  have hp := T.petri_comparison
  have hs := T.separating_comparison
  calc
    _ = |(T.toSpecialization.mass .petri - Real.log (n : ℝ)) +
        (-2 * T.toSpecialization.mass .separating)| := by
          unfold hyperellipticMass
          congr 1
          ring
    _ ≤ |T.toSpecialization.mass .petri - Real.log (n : ℝ)| +
        |-2 * T.toSpecialization.mass .separating| := abs_add_le _ _
    _ = |T.toSpecialization.mass .petri - Real.log (n : ℝ)| +
        2 * |T.toSpecialization.mass .separating| := by
          rw [abs_mul]
          norm_num
    _ ≤ _ := add_le_add hp (mul_le_mul_of_nonneg_left hs (by norm_num))

end TraitSectionRealization
end Realization

end ArithCoh.Parshin.PrymFixedModelRealization
