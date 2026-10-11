import RequestProject.Faltings.Calculus.ForwardOriginalSurfaceFibreWeightedSum

/-!
# Faltings §2: actual ORIGINAL finite contribution as a finite-fibre local sum

The predecessor file derives a pointwise and sumwise equality for the
Genuine H×V quotient and its residue weights. This file applies it
to the PREEXISTING source-shaped arithmetic contribution

  originalHorizontalVertical_finiteContribution_of_onlyFibreKernel.

This is NOT an invented arithmetic pairing or a restated number-valued
axiom: it reduces that original definition to its true weighted sum
and uses the already constructed point equivalence and two local
geometric identities.

The sole remaining input is `hKernel`, the exact real
scheme-theoretic Cartier base-change condition. Once the isolated
ambient stalk branch is compiler/kernel verified, it can discharge
that input and remove it from this theorem. The further equality
of the fibre-local sum with `log #Γ(W_v)` is an INDEPENDENT
finite-algebra logarithmic mass step and is not asserted here.

SOURCE WIP; targeted Lean 4.28 / pinned Mathlib checks pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The ORIGINAL finite H×V arithmetic source contribution,
already defined from actual two-stalk ideal lengths, equals
the residue-weighted local-factor mass of its genuine finite
tensor fibre; the source geometric kernel comparison hKernel
is the only prerequisite. -/
theorem originalHorizontalVertical_actualContribution_eq_fibreTensorLocalWeightedSum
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
    originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
      C E v hKernel =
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
  unfold originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
    originalHorizontalVertical_finiteContribution_of_fibreKernel
    originalHorizontalVertical_finiteContribution
  exact originalHorizontalVertical_sourceSum_eq_fibreTensorLocalWeightedSum
    C E v hKernel

end ArithCoh.Faltings.Calculus
