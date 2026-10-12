import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalSectionCartier
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierFiltration

/-!
# The original universal ordered double-point quotient: produced Cartier cancellation

The geometric theorem in UniversalSectionCartier produces, at EVERY
ordered parameter point b and every prescribed affine neighborhood of
either real tautological section point, an ACTUAL regular principal
generator of the original section ideal.

The algebraic predecessor in UniversalCartierFiltration proves that
multiplication by any regular principal generator identifies the
kernel of passage from I1 to I1/(I1 I2) with I2.

Here we COMPOSE these two independent genuine pieces:
for every b and every original affine chart containing s1(b),
there is a smaller original principal chart with a produced
regular parameter t such that

  I1=(t),
  for all r:  t*r ∈ I1 I2  iff  r ∈ I2.

The same holds with s1 and s2 reversed.  Thus the intermediate
relative double quotient is locally described by the genuine
restriction of the first Cartier equation to the second section,
including their diagonal collision.  There is NO supplied
regular equation or artificial isomorphism hypothesis in either
final existential statement.

This is the next concrete local predecessor to the sheaf-level
I1/(I1 I2) ≅ (s2)_*(s2^*I1) and relative finite-flat degree two;
it is NOT that global sheaf isomorphism and NOT d_*O_D rank two.
Source only.  No compilation or workflow.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open nonZeroDivisors

namespace ArithCoh.Archimedean

/-- The cancellation map of a genuine regular Cartier equation is
injective. This derives injectivity from a mathematically standard
non-zero-divisor predicate instead of assuming a second condition. -/
theorem cartierLeftMultiplication_injective
    (R : Type*) [CommRing R] (t : R)
    (ht : t ∈ nonZeroDivisors R) :
    Function.Injective (fun r : R => t * r) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff_right.mp ht)
  calc
    (x - y) * t = t * (x - y) := mul_comm _ _
    _ = t * x - t * y := mul_sub t x y
    _ = 0 := sub_eq_zero.mpr (congrArg (fun z : R => t * z) hxy)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- At EVERY original ordered parameter point, the FIRST real
tautological section admits an explicitly PRODUCED Cartier chart
whose equation cancels from the genuine universal product ideal,
leaving exactly the SECOND original section ideal. -/
theorem complexFibreOriginalOrderedFirstSection_exists_localQuotientCancellation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ)
    (V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (hb : complexFibreOriginalOrderedDoubleSectionFirst C σ b ∈ V.1) :
    ∃ a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V.1),
      complexFibreOriginalOrderedDoubleSectionFirst C σ b ∈
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      ∃ t : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
          (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
        t ∈ nonZeroDivisors
          Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
        (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
          Ideal.span {t} ∧
        ∀ r : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
          (t * r ∈ complexFibreOriginalOrderedAffineDoubleIdeal
            C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) ↔
          r ∈ complexFibreOriginalOrderedAffineSecondIdeal
            C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)) := by
  obtain ⟨a, ha, t, ht, hCartier⟩ :=
    complexFibreOriginalOrderedFirstSection_cartierEquation
      C σ hSmooth b V hb
  refine ⟨a, ha, t, ht, hCartier, ?_⟩
  intro r
  exact complexFibreOriginalOrderedAffineFirstCartier_cancellation
    C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)
    t hCartier
    (cartierLeftMultiplication_injective
      (Γ(complexFibreOriginalOrderedDoubleTotal C σ,
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a)) t ht)
    r

/-- The same LOCAL quotient cancellation is actually produced
for the SECOND section, so no order choice is necessary even at
collision.  This reuses the second original Cartier existence,
not an arbitrary chosen second point coordinate. -/
theorem complexFibreOriginalOrderedSecondSection_exists_localQuotientCancellation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ)
    (V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (hb : complexFibreOriginalOrderedDoubleSectionSecond C σ b ∈ V.1) :
    ∃ a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V.1),
      complexFibreOriginalOrderedDoubleSectionSecond C σ b ∈
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      ∃ t : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
          (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
        t ∈ nonZeroDivisors
          Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
        (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
          Ideal.span {t} ∧
        ∀ r : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
          (t * r ∈ complexFibreOriginalOrderedAffineDoubleIdeal
            C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) ↔
          r ∈ complexFibreOriginalOrderedAffineFirstIdeal
            C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)) := by
  obtain ⟨a, ha, t, ht, hCartier⟩ :=
    complexFibreOriginalOrderedSecondSection_cartierEquation
      C σ hSmooth b V hb
  refine ⟨a, ha, t, ht, hCartier, ?_⟩
  intro r
  exact complexFibreOriginalOrderedAffineSecondCartier_cancellation
    C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)
    t hCartier
    (cartierLeftMultiplication_injective
      (Γ(complexFibreOriginalOrderedDoubleTotal C σ,
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a)) t ht)
    r

end ArithCoh.Archimedean
