import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalProduct
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings 1984 forward §2: total special-fibre dimension splits over actual local rings

This continues ForwardOriginalFibreLocalProduct. The base field F is
FINITE and the commutative F-algebra A is FINITE AS A SET. No
reducedness, residue-degree-one, or multiplicity-one hypothesis is
imposed on A.

Already available:
  #A = (#F) ^ finrank_F A;
  #A = product_(q : Spec A) #A_q.

The local rings A_q are also finite (the original Artinian
localization is a SURJECTIVE image of A), hence
  #A_q = (#F) ^ finrank_F A_q.

Combine the three equalities, use the finite-field bound #F >= 2,
and cancel powers:

  finrank_F A = sum_(q : PrimeSpectrum A) finrank_F A_q.

This is genuine local decomposition of the *total special-fibre
VECTOR-SPACE DEGREE*, preceding (but NOT yet equal to) the desired
Faltings sum of surface Cartier lengths times residue field degrees.
The latter requires the original vertical surface-ideal comparison
and a local Jordan–Hölder length calculation.

Pinned Mathlib constituents:
  Module.natCard_eq_pow_finrank;
  IsArtinianRing.localization_surjective;
  Finset.prod_pow_eq_pow_sum;
  Nat.pow_right_injective.
No independent numerical mass, affine ring, or arbitrary divisor is
supplied as input. Source-only WIP, not typechecked or kernel-audited.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The dimension of an ACTUAL localization A_q over the original
base field F. The algebra structure is the composite of the given
F→A and the canonical A→A_q; it is not independently supplied. -/
noncomputable def finiteAlgebra_localFinrank
    (F A : Type*) [Field F] [CommRing A] [Algebra F A]
    (q : PrimeSpectrum A) : ℕ := by
  letI : Algebra F (Localization.AtPrime q.asIdeal) :=
    ((algebraMap A (Localization.AtPrime q.asIdeal)).comp
      (algebraMap F A)).toAlgebra
  exact Module.finrank F (Localization.AtPrime q.asIdeal)

/-- Local cardinality is the base field size raised to the
TRUE dimension of the localized algebra at the given prime.
Finiteness is derived from finite A, Artinian localization and
the original canonical algebra map. -/
theorem finiteFieldAlgebra_localCard_eq_pow_finrank
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A]
    (q : PrimeSpectrum A) :
    Nat.card (Localization.AtPrime q.asIdeal) =
      Nat.card F ^ finiteAlgebra_localFinrank F A q := by
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Algebra F (Localization.AtPrime q.asIdeal) :=
    ((algebraMap A (Localization.AtPrime q.asIdeal)).comp
      (algebraMap F A)).toAlgebra
  letI : Finite (Localization.AtPrime q.asIdeal) :=
    Finite.of_surjective
      (algebraMap A (Localization.AtPrime q.asIdeal))
      (IsArtinianRing.localization_surjective
        q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal))
  letI : Module.Finite F (Localization.AtPrime q.asIdeal) :=
    Module.Finite.of_finite
  change Nat.card (Localization.AtPrime q.asIdeal) =
    Nat.card F ^ Module.finrank F (Localization.AtPrime q.asIdeal)
  exact Module.natCard_eq_pow_finrank

/-- Exact LOCAL DEGREE SUM for a finite commutative algebra over
a finite field, valid even for nonreduced finite Artinian rings.
The proof cancels powers of the genuine finite field cardinality,
so no unproved linear equivalence or arbitrary length is passed. -/
theorem finiteFieldAlgebra_finrank_eq_sum_local
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A] :
    Module.finrank F A =
      ∑ q : PrimeSpectrum A, finiteAlgebra_localFinrank F A q := by
  classical
  letI : Module.Finite F A := Module.Finite.of_finite
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have hCard :
      Nat.card F ^ Module.finrank F A =
        ∏ q : PrimeSpectrum A,
          Nat.card (Localization.AtPrime q.asIdeal) :=
    (Module.natCard_eq_pow_finrank (K := F) (V := A)).symm.trans
      (finiteArtinian_card_eq_prod_local A)
  have hLocal :
      Nat.card F ^ Module.finrank F A =
        Nat.card F ^
          (∑ q : PrimeSpectrum A, finiteAlgebra_localFinrank F A q) := by
    calc
      _ = ∏ q : PrimeSpectrum A,
            Nat.card (Localization.AtPrime q.asIdeal) := hCard
      _ = ∏ q : PrimeSpectrum A,
            Nat.card F ^ finiteAlgebra_localFinrank F A q := by
        apply Finset.prod_congr rfl
        intro q _
        exact finiteFieldAlgebra_localCard_eq_pow_finrank F A q
      _ = _ := Finset.prod_pow_eq_pow_sum
  exact Nat.pow_right_injective
    (Finite.one_lt_card : 2 ≤ Nat.card F) hLocal

variable {K : Type*} [Field K] [NumberField K]

/-- Source-specific version on the ORIGINAL horizontal effective
Cartier divisor's *actual finite-place tensor fibre*. The true
residue field κ(v) and the true affine tensor coordinate ring
are used directly, with all finiteness derived from DRR. -/
theorem originalHorizontal_fibreTensor_finrank_eq_sum_local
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
    Module.finrank
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) =
      ∑ q : PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
        finiteAlgebra_localFinrank
          ((Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))
          (Γ(E.D, ⊤) ⊗[𝓞 K]
            (Spec (CommRingCat.of (𝓞 K))).residueField
              (originalFiniteBasePrime v)) q := by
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
  letI : Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    originalFinitePrime_schemeResidueFinite v
  letI : Finite
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  exact finiteFieldAlgebra_finrank_eq_sum_local
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))
    (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))

end ArithCoh.Faltings.Calculus
