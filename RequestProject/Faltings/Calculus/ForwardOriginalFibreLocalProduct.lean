import RequestProject.Faltings.Calculus.ForwardOriginalFibreCardinalDegree
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Faltings 1984 forward §2: actual finite-fibre local cardinality product

The earlier forward sweep constructed the ORIGINAL special fibre of the
finite-flat horizontal DRR Cartier divisor E at a genuine nonzero prime v:

  W_v = (E.ι ≫ C.f).fiber(v)
      ≅ Spec T_v,
  T_v := Γ(E.D,⊤) ⊗[O_K] κ(v).

Its coordinate ring T_v is finite (as a SET), and the previous wave
proved the source-specific arithmetic mass equation

  #T_v = (#κ(v)) ^ finrank_(κ(v)) T_v.

This module gives the next genuinely LOCAL statement:

  #T_v = ∏_(q : Spec T_v) #((T_v)_q).

No restriction to reduced fibres or residue degree one is used.
Nilpotents and ramification remain in each finite Artinian LOCAL RING.

Proof strategy:
1. For a finite commutative ring T, show T is Artinian.
2. The pinned Mathlib theorem
     PrimeSpectrum.toPiLocalization_bijective
   gives the ACTUAL canonical equivalence
     T ≃+* Π_(q : PrimeSpectrum T) Localization.AtPrime q.asIdeal.
3. Nat.card_congr and Nat.card_pi produce the exact product formula.
4. Specialize to the actual finite T_v, then transfer to Γ(W_v) using
   the already constructed ORIGINAL scheme-level Γ-fibre isomorphism.
5. Combine the previous finrank cardinality formula with the product
   identity, without introducing numeric intersection hypotheses.

The product formula is deliberately NOT labelled as a sum of
surface-stalk Cartier lengths. Its next predecessor is the actual
local-quotient length/residue-degree decomposition, together with
the still-open original vertical surface-ideal localization comparison.

Source-level Lean draft ONLY. Pinned local elaboration and kernel
checks are unexecuted; no full Faltings theorem is claimed.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The CANONICAL product of all true prime localizations of a finite
commutative ring. It uses the original Mathlib ring homomorphism
T → Π_q T_q, whose bijectivity follows from Artinianity and the
discrete topology on the actual prime spectrum. -/
noncomputable def finiteArtinian_localProductEquiv
    (T : Type*) [CommRing T] [Finite T] :
    T ≃+* (∀ q : PrimeSpectrum T, Localization.AtPrime q.asIdeal) := by
  letI : IsArtinianRing T := isArtinian_of_finite
  letI : DiscreteTopology (PrimeSpectrum T) := inferInstance
  change T ≃+* PrimeSpectrum.PiLocalization T
  exact RingEquiv.ofBijective
    (PrimeSpectrum.toPiLocalization T)
    PrimeSpectrum.toPiLocalization_bijective

/-- Exact cardinality of a finite ring as the PRODUCT of the
cardinalities of its genuine Artinian local factors.
Not an arbitrary chosen decomposition or an assumed local mass. -/
theorem finiteArtinian_card_eq_prod_local
    (T : Type*) [CommRing T] [Finite T] :
    Nat.card T =
      ∏ q : PrimeSpectrum T,
        Nat.card (Localization.AtPrime q.asIdeal) := by
  classical
  letI : IsArtinianRing T := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
  rw [Nat.card_congr (finiteArtinian_localProductEquiv T).toEquiv,
      Nat.card_pi]

variable {K : Type*} [Field K] [NumberField K]

/-- Specialize the canonical Artinian product to the ORIGINAL
finite horizontal DRR divisor's scheme-theoretic fibre ring
T_v = Γ(E.D) ⊗[O_K] κ(v). No chosen finite ring model is supplied. -/
theorem originalHorizontal_fibreTensor_card_eq_prod_local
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
    Nat.card (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) =
      ∏ q : PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
        Nat.card (Localization.AtPrime q.asIdeal) := by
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
  exact finiteArtinian_card_eq_prod_local T

/-- The cardinality of GLOBAL SECTIONS OF THE ACTUAL SCHEME
W_v is the product of its finite affine prime-localization
cardinalities. This is transported by the genuine Γ(W_v) ≅ T_v
obtained from the original DRR geometric fibre. -/
theorem originalHorizontal_actualFibre_globalCard_eq_prod_local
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
    Nat.card
      Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤) =
      ∏ q : PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
        Nat.card (Localization.AtPrime q.asIdeal) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  have hCard :
      Nat.card Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤) =
      Nat.card (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Nat.card_congr
      (originalHorizontal_fibreGlobalTensorIso C E
        (originalFiniteBasePrime v)).commRingCatIsoToRingEquiv.toEquiv
  rw [hCard]
  exact originalHorizontal_fibreTensor_card_eq_prod_local C E v

/-- The original finite-place arithmetic base degree and the
product of all local factor cardinalities are EXACTLY equal.
This is the finite Artinian decomposition of the earlier
degree formula, WITHOUT yet claiming local Cartier lengths. -/
theorem originalHorizontal_fibre_finrank_pow_eq_prod_local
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
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
      Algebra.TensorProduct.rightAlgebra
    Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) ^
      Module.finrank
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) =
      ∏ q : PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
        Nat.card (Localization.AtPrime q.asIdeal) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.rightAlgebra
  calc
    _ = Nat.card (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
      (originalHorizontal_fibreTensor_card_eq_pow_finrank C E v).symm
    _ = _ := originalHorizontal_fibreTensor_card_eq_prod_local C E v

end ArithCoh.Faltings.Calculus
