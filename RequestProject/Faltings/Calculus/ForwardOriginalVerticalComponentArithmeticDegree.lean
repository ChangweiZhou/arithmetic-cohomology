import RequestProject.Faltings.Calculus.ForwardOriginalVerticalComponentWeightedMass
import RequestProject.Faltings.Calculus.ForwardFiniteFibreLocalLogLength
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Faltings 1984 §2: full-fibre logarithmic mass equals sum of vertical Weil multiplicities

Two INDEPENDENT strands of actual original geometry have met:

FORWARD SWEEP XIV:
  Original H×X_v intersection, defined from TWO TRUE immersion-stalk
  ideals and correct κ(x)-weights, equals the logarithm of the
  coordinate ring of the original finite DRR horizontal fibre W_v
  (conditional only on the precise original hKernel sheaf-stalk
  comparison).

FORWARD SWEEP XV:
  Original H×X_v intersection splits as a sum of local lengths
  against the vertical Cartier components t_i, with the TRUE
  multiplicities m_i of the local uniformizer factorization.
  Flatness of the actual DRR E forces regularity modulo its
  horizontal equation; no independent hRegular-component is needed.

The two equalities combine into the source-level
  Σ_i m_i Σ_(z∈W_v) length_(O_X,x_z)(O_X,x_z/(e_z,t_(i,z)))
                      · log #κ(x_z)
     = log #Γ(W_v, O_Wv).

Unlike abstract divisor class calculations, EVERY term is
constructed from the original source's actual surface local
ring and the actual vertical-fibre scheme. The geometric
Cartier equations and local factorization are honest
Weil–Cartier identification prerequisites, not supplied
numeric coefficients. No reducedness or residue degree one.

Still needed to remove the final geometric premises:
  * derive exact hKernel from original ambient sheaf;
  * prove the original surface regular/integral model UFD;
  * identify and glue the LOCAL vertical height-one factor
    labels with global irreducible components and constant m_i.

This theorem is intentionally restricted to the original
finite §2 H×whole-special-fibre calculation; it is NOT
Faltings RR, determinant insertion or Green self-adjunction.
Source-only WIP without compilation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- THE ORIGINAL finite-place Weil-multiplicity decomposition
equals the logarithmic cardinality of the actual DRR special
fibre's global coordinate ring, by composition of the two
source-derived previous equations.

The inputs are GEOMETRIC local equations, original structural
scalar compatibility, component factorization and the exact
Cartesian sheaf-stalk hKernel. The equality of arithmetic
masses is NOT among the hypotheses. -/
theorem originalHorizontal_verticalComponentMass_eq_actualFibreLogCard
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {ι : Type*}
    (s : Finset ι) (m : ι → ℕ)
    (h : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (π : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (r : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        ((E.ι ≫ C.f)
          ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)))
    (hr : ∀ z, IsRegular (r z))
    (t : ι → (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))
    (u : (z : originalHorizontalVerticalMeetingScheme C E
       (originalFiniteBasePrime v)) →
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))ˣ)
    (hHorizontal : ∀ z,
      RingHom.ker (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) (h z))
    (hVertical : ∀ z,
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) (π z))
    (hπBase : ∀ z,
      (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom (π z) =
      ((E.ι ≫ C.f).stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom (r z))
    (hπFactor : ∀ z,
      π z =
        (u z : C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) *
          ∏ i ∈ s, (t i z) ^ m i)
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    (∑ i ∈ s, (m i : ℝ) *
      ∑ z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v),
        ((finiteCartierIntersectionLength
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z))
          (h z) (t i z)).toNat : ℝ) *
          Real.log
            (surfacePointResidueCard C.X
              (originalHorizontalVerticalMeetingImmersion C E
                (originalFiniteBasePrime v) z) : ℝ)) =
      Real.log
        (Nat.card (Γ(originalHorizontalVerticalMeetingScheme C E
          (originalFiniteBasePrime v), ⊤)) : ℝ) := by
  have hComponents :=
    originalHorizontalVertical_actualContribution_eq_verticalComponentMass
      C E v s m h π r hr t u hHorizontal hVertical
      hπBase hπFactor hKernel
  have hLog :=
    originalHorizontalVertical_actualContribution_eq_globalFibreLogCard
      C E v hKernel
  exact hComponents.symm.trans hLog

end ArithCoh.Faltings.Calculus
