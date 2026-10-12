import RequestProject.Faltings.Calculus.ForwardOriginalSurfaceFibreResidue
import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalLengthDegreeSum
import RequestProject.Faltings.Calculus.ForwardOriginalFibreArithmeticLocalMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings 1984 forward §2: true SURFACE local arithmetic weights = original affine fibre weights

Previous isolated sweeps constructed two independently source-grounded sides:

SURFACE:
  sum_(z ∈ W_v) length_(O_X,x)(O_X,x/(I_H+I_v)) * log #κ(X,x).

AFFINE FIBRE:
  T_v = Γ(E.D)⊗[O_K]κ(v),
  sum_(q ∈ Spec T_v) length_(T_v,q)(T_v,q) * log #κ(T_v,q).

The preceding two modules now identify the ACTUAL length and
ACTUAL residue-field cardinality at each corresponding point,
conditional ONLY on the precisely named original scheme-theoretic
hKernel (from the ORIGINAL vertical surface immersion).

Here the index change q = alpha(z) is an EQUIVALENCE of the actual
scheme's points, obtained from the existing original affine-fibre
SCHEME ISO. There is no chosen finite point list, no artificial
bijection of arithmetic intersection data, no assumption that
surface points have residue degree one, and no normalization
of nonreduced fibres.

The displayed equality is the exact source geometric bridge needed
to attach the finite Artinian log-cardinality mass calculation
to Faltings' original H×V intersection sum.

This remains a CONDITIONAL Lean SOURCE candidate: the separate
ambient-stalk branch attempts to discharge hKernel but has not been
compiled or kernel verified; neither have the declarations here.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The original fibre Spec(T_v) has EXACTLY the same points
as the original W_v, not merely equally many points.
The equivalence is constructed from the canonical source
scheme isomorphism W_v ≅ Spec(T_v). -/
noncomputable def originalHorizontal_verticalFibrePointEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v) ≃
    PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let α := originalHorizontal_fibreTensorSpecIso C E
    (originalFiniteBasePrime v)
  exact {
    toFun := α.hom
    invFun := α.inv
    left_inv := Scheme.hom_inv_apply α
    right_inv := Scheme.inv_hom_apply α
  }

/-- For the ORIGINAL geometric intersection point z, the
finite arithmetic source summand equals the corresponding
localized-fibre summand, with the full residue weight preserved.
This proof uses TWO previous derived identities, not a numerical
intersection formula as a hypothesis. -/
theorem originalHorizontalVertical_localWeightedTerm_eq_fibreTensorLocal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    let T := Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)
    let q : PrimeSpectrum T :=
      (originalHorizontal_fibreTensorSpecIso C E
        (originalFiniteBasePrime v)).hom z
    ((originalHorizontalVertical_localIntersectionLength C E
      (originalFiniteBasePrime v) z).toNat : ℝ) *
      Real.log
        (surfacePointResidueCard C.X
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z) : ℝ) =
    ((Module.length (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q.asIdeal)).toNat : ℝ) *
      Real.log (Nat.card (IsLocalRing.ResidueField
        (Localization.AtPrime q.asIdeal)) : ℝ) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  rw [originalHorizontalVertical_localLength_eq_fibreTensorLocalLength
        C E v z hKernel,
      originalHorizontalVertical_surfaceResidueCard_eq_fibreTensorLocal
        C E v z]

/-- Reindex the ORIGINAL finite arithmetic H×V intersection
sum over the TRUE affine prime points of the actual special
fibre. Only the ORIGINAL geometric `hKernel` condition is
an explicit premise; no local length or residue-cardinality
equality is passed by the caller. -/
theorem originalHorizontalVertical_sourceSum_eq_fibreTensorLocalWeightedSum
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    let T := Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)
    letI : Finite T := originalHorizontal_fibreTensorSpecRing_finite C E v
    letI : IsArtinianRing T := isArtinian_of_finite
    letI : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
    letI : Finite (originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :=
      originalHorizontalVerticalMeeting_finite C E (originalFiniteBasePrime v)
    letI : Fintype (originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) := Fintype.ofFinite _
    (∑ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      ((originalHorizontalVertical_localIntersectionLength C E
        (originalFiniteBasePrime v) z).toNat : ℝ) *
        Real.log
          (surfacePointResidueCard C.X
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z) : ℝ)) =
    ∑ q : PrimeSpectrum T,
      ((Module.length (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal)).toNat : ℝ) *
        Real.log (Nat.card (IsLocalRing.ResidueField
          (Localization.AtPrime q.asIdeal)) : ℝ) := by
  classical
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
  letI : Finite T :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : IsArtinianRing T := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
  letI : Finite (originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :=
    originalHorizontalVerticalMeeting_finite C E (originalFiniteBasePrime v)
  letI : Fintype (originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) := Fintype.ofFinite _
  let e := originalHorizontal_verticalFibrePointEquiv C E v
  exact Fintype.sum_equiv e _ _ (fun z =>
    originalHorizontalVertical_localWeightedTerm_eq_fibreTensorLocal
      C E v z (hKernel z))

end ArithCoh.Faltings.Calculus
