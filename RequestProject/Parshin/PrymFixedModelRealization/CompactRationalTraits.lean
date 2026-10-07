import RequestProject.Parshin.PrymFixedModelRealization.CompactRational
import RequestProject.Parshin.PrymFixedModelRealization.TraitComparison

/-!
Rational compact-locus closure composed with actual Dedekind section orders
and vertical Cartier pullbacks. Uniform finite errors are derived from one
fixed comparison model and e/f/d, rather than supplied as producer fields.
The Hodge degree uses the primitive O(3) line frame and its global metric
ratio; no Petri order, nor the zero section u³ at u=0, is used.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymFixedModelRealization
open PrymDoubleConic IsDedekindDomain

section PrimitiveCoordinates

theorem primitive_radialLength_pos {u v : ℤ}
    (hPrimitive : Nat.Coprime u.natAbs v.natAbs) :
    0 < radialLength (u : ℝ) (v : ℝ) := by
  apply radialLength_pos
  by_cases hu : u = 0
  · right
    have hv : v ≠ 0 := by
      intro hv
      subst u
      subst v
      exact Nat.not_coprime_zero_zero hPrimitive
    exact_mod_cast hv
  · left
    exact_mod_cast hu

theorem compact_boundary_integer_nonzero (C : CompactSmoothDirections)
    {u v : ℤ} (hPrimitive : Nat.Coprime u.natAbs v.natAbs)
    (hC : unitRepresentative (u : ℝ) (v : ℝ) ∈ C.carrier) :
    boundaryHomogeneousIntegerValue u v ≠ 0 := by
  have hρ := primitive_radialLength_pos hPrimitive
  have hn : boundaryHomogeneousValue (u : ℝ) (v : ℝ) ≠ 0 := by
    rw [boundaryHomogeneousValue_normalize hρ]
    exact mul_ne_zero (pow_ne_zero 26 (ne_of_gt hρ)) (C.boundary_nonzero _ hC)
  rw [← boundaryHomogeneousIntegerValue_cast] at hn
  exact_mod_cast hn

end PrimitiveCoordinates

section ActualTraits
variable {E V F R K : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K]
  {M : FixedComparisonModel E V}

/-- One actual nonzero stable-boundary section in primitive homogeneous
coordinates. Its ratios use the fixed vertical boundary comparison. -/
structure RationalBoundarySection (T : VerticalTraitRealization (F := F) M)
    (u v : ℤ) (hN : boundaryHomogeneousIntegerValue u v ≠ 0) where
  primitive : Nat.Coprime u.natAbs v.natAbs
  valuation : ℕ → F → HeightOneSpectrum R
  globalSection : Kˣ
  integralFrame : ℕ → F → Kˣ
  contains_horizontal : (boundaryHomogeneousIntegerValue u v).natAbs.primeFactors ⊆ T.primes
  integer_order : ∀ p ∈ T.primes, ∀ w ∈ T.places p,
    sectionOrder (valuation p w)
      (integerSection (K := K) (boundaryHomogeneousIntegerValue u v) hN) =
        (T.ramification p w : ℤ) * (padicValInt p (boundaryHomogeneousIntegerValue u v) : ℤ)
  ratio_order : ∀ p ∈ T.primes, ∀ w ∈ T.places p,
    sectionOrder (valuation p w)
      ((globalSection / integralFrame p w) /
        integerSection (K := K) (boundaryHomogeneousIntegerValue u v) hN) =
      T.pullback p w (M.vertical .boundary)

namespace RationalBoundarySection
variable {T : VerticalTraitRealization (F := F) M} {u v : ℤ}
  {hN : boundaryHomogeneousIntegerValue u v ≠ 0}
  (S : RationalBoundarySection (R := R) (K := K) T u v hN)

/-- Boundary mass on the represented finite place set, computed from the
actual section's Dedekind orders and normalized by the extension degree.
The number-field adapter separately proves omitted-place vanishing from
the exact global Cartier and section/frame compatibility. -/
def mass : ℝ := T.normalizedMass (fun p w =>
  (sectionOrder (S.valuation p w) (S.globalSection / S.integralFrame p w) : ℝ))

theorem mass_comparison :
    |S.mass - Real.log (|boundaryHomogeneousValue (u : ℝ) (v : ℝ)|)| ≤
      M.errorConstant .boundary := by
  have h := T.section_mass_comparison .boundary (boundaryHomogeneousIntegerValue u v) hN
    S.valuation S.globalSection S.integralFrame S.contains_horizontal S.integer_order S.ratio_order
  simpa only [mass, boundaryHomogeneousIntegerValue_cast] using h

end RationalBoundarySection

/-- Actual section ratios and vertical pullbacks discharge the finite
comparisons inside this theorem. The degree-formula hypothesis is the
ordinary arithmetic degree of the primitive Hodge-line frame; no final
height estimate, bounded metric error, Petri contact, or dyadic vanishing
is an input. -/
theorem compact_rational_trait_noether_closure (C : CompactSmoothDirections)
    (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio C.carrier)
    (hPositive : ∀ z ∈ C.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta C.carrier) (constant : ℝ) :
    ∃ CH CD CW CS : ℝ, ∀ (u v : ℤ)
      (T : VerticalTraitRealization (F := F) M)
      (hN : boundaryHomogeneousIntegerValue u v ≠ 0)
      (S : RationalBoundarySection (R := R) (K := K) T u v hN) (height W : ℝ),
      unitRepresentative (u : ℝ) (v : ℝ) ∈ C.carrier →
      (height = T.verticalMass .hodge -
        Real.log (comparedPrimitiveNorm 3 ratio (u : ℝ) (v : ℝ))) →
      (12*height = W + S.mass +
        delta (unitRepresentative (u : ℝ) (v : ℝ)) + constant) →
      |height-3*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CH ∧
      |S.mass-26*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CD ∧
      |W-10*fubiniStudyHeight (u : ℝ) (v : ℝ)| ≤ CW ∧
      |W-(5/13 : ℝ)*S.mass| ≤ CS := by
  obtain ⟨CH,CD,CW,CS,h⟩ := compact_rational_noether_closure C ratio delta
    hRatio hPositive hDelta constant (M.errorConstant .hodge) (M.errorConstant .boundary)
  refine ⟨CH,CD,CW,CS, ?_⟩
  intro u v T hN S height W hC hDegree hNoether
  have hρ := primitive_radialLength_pos S.primitive
  have hEq : height = comparedPrimitiveHeight (T.verticalMass .hodge) ratio (u : ℝ) (v : ℝ) :=
    hDegree
  rw [hEq] at hNoether ⊢
  exact h (u : ℝ) (v : ℝ) (T.verticalMass .hodge) S.mass W hρ hC
    (T.vertical_mass_bound .hodge) S.mass_comparison hNoether

/-- Every cofinal sequence of rational heights in the fixed compact smooth
locus has the same slope. The finite errors are obtained inside the closure
from the actual fixed-model trait realizations. -/
theorem compact_rational_trait_noether_ratio_limit {A : Type*} {l : Filter A}
    (C : CompactSmoothDirections) (ratio delta : ℝ × ℝ → ℝ)
    (hRatio : ContinuousOn ratio C.carrier)
    (hPositive : ∀ z ∈ C.carrier, 0 < ratio z)
    (hDelta : ContinuousOn delta C.carrier) (constant : ℝ)
    (u v : A → ℤ) (T : A → VerticalTraitRealization (F := F) M)
    (hN : ∀ a, boundaryHomogeneousIntegerValue (u a) (v a) ≠ 0)
    (S : ∀ a, RationalBoundarySection (R := R) (K := K)
      (T a) (u a) (v a) (hN a)) (height W : A → ℝ)
    (hL : Filter.Tendsto (fun a => fubiniStudyHeight (u a : ℝ) (v a : ℝ)) l Filter.atTop)
    (hC : ∀ a, unitRepresentative (u a : ℝ) (v a : ℝ) ∈ C.carrier)
    (hDegree : ∀ a, height a = (T a).verticalMass .hodge -
      Real.log (comparedPrimitiveNorm 3 ratio (u a : ℝ) (v a : ℝ)))
    (hNoether : ∀ a, 12*height a = W a + (S a).mass +
      delta (unitRepresentative (u a : ℝ) (v a : ℝ)) + constant) :
    Filter.Tendsto (fun a => W a/(S a).mass) l (nhds (5/13 : ℝ)) := by
  obtain ⟨CH,CD,CW,CS,h⟩ := compact_rational_trait_noether_closure
    (F := F) (R := R) (K := K) (M := M)
    C ratio delta hRatio hPositive hDelta constant
  apply fixed_family_ratio_limit hL
  · intro a
    exact (h (u a) (v a) (T a) (hN a) (S a) (height a) (W a)
      (hC a) (hDegree a) (hNoether a)).2.2.1
  · intro a
    exact (h (u a) (v a) (T a) (hN a) (S a) (height a) (W a)
      (hC a) (hDegree a) (hNoether a)).2.1

end ActualTraits
end ArithCoh.Parshin.PrymFixedModelRealization
