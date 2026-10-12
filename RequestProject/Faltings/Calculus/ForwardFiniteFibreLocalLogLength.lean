import RequestProject.Faltings.Calculus.ForwardOriginalSourceFiniteContributionTransport
import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalProduct
import RequestProject.Faltings.Calculus.ForwardFiniteFibreLocalLengthWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.Finiteness

/-!
# Faltings 1984 §2 — local Artinian logarithmic mass = actual fibre log-cardinality

For a finite (possibly NONREDUCED) commutative algebra A over
a finite field F, the earlier source already obtained

   #A = product_(q in Spec A) #(A_q),

and, for each true Artinian local factor A_q, the preceding
finite-length composition-series proof gives

   dim_F A_q = length_(A_q)(A_q) * [kappa(q):F].

This module derives, with NO reducedness or residue-degree-one
premise, the fully weighted LOGARITHMIC equality

  log #A = sum_q length_(A_q)(A_q) * log #kappa(q).

The key pointwise formula
  #(A_q) = (#kappa(q)) ^ length_(A_q)(A_q)
is obtained from pinned Mathlib's finite vector-space cardinality
and the SOURCE composition-series length formula.
The finiteness of the local length is proved, not substituted by
ENat.toNat(⊤)=0.

The final theorems specialize this exact algebraic statement
to the TRUE original DRR finite Cartier fibre
  W_v ≅ Spec(T_v), T_v=Γ(E.D)⊗[O_K]kappa(v),
and combine it with the PREEXISTING original H×V finite
arithmetic contribution via the separately derived surface
local quotient/residue/point reindexing.

The resulting Faltings whole-fibre finite-place identity is
conditional ONLY on the precisely named original vertical
stalk kernel base-change theorem `hKernel`:
  arithmetic H×V finite contribution = log #Γ(W_v).

This is NOT the full arithmetic intersection theory:
individual vertical components/multiplicities, archimedean
Green normalization and determinant/Noether identities remain.

CRITICAL: THIS FILE IS LEAN SOURCE WIP, not a verified proof.
Its predecessor files and the separate ambient hKernel candidate
are uncompiled. No claims of kernel acceptance or Faltings
RR/Noether are made here.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

/-- A finite F-algebra localized at a TRUE point q has cardinality
equal to that of its residue field raised to the actual
composition length. This detects nilpotent thickness and
arbitrary residue extension degrees. -/
theorem finiteFieldAlgebra_localCard_eq_residueCard_pow_length
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A]
    (q : PrimeSpectrum A) :
    letI : IsArtinianRing A := isArtinian_of_finite
    letI : Algebra F (Localization.AtPrime q.asIdeal) :=
      ((algebraMap A (Localization.AtPrime q.asIdeal)).comp
        (algebraMap F A)).toAlgebra
    Nat.card (Localization.AtPrime q.asIdeal) =
      Nat.card (IsLocalRing.ResidueField
        (Localization.AtPrime q.asIdeal)) ^
        (Module.length (Localization.AtPrime q.asIdeal)
          (Localization.AtPrime q.asIdeal)).toNat := by
  letI : IsArtinianRing A := isArtinian_of_finite
  let L := Localization.AtPrime q.asIdeal
  letI : Algebra F L :=
    ((algebraMap A L).comp (algebraMap F A)).toAlgebra
  letI : Finite L :=
    Finite.of_surjective (algebraMap A L)
      (IsArtinianRing.localization_surjective q.asIdeal.primeCompl L)
  let κ := IsLocalRing.ResidueField L
  letI : Finite κ :=
    Finite.of_surjective (IsLocalRing.residue L)
      (IsLocalRing.residue_surjective (R := L))
  letI : Module.Finite F κ := Module.Finite.of_finite
  have hDegree :
      (Module.finrank F L : ℕ∞) =
        Module.length L L * (Module.finrank F κ : ℕ∞) := by
    change (finiteAlgebra_localFinrank F A q : ℕ∞) =
      Module.length L L * (Module.finrank F κ : ℕ∞)
    exact finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank F A q
  have hLengthFinite : Module.length L L ≠ ⊤ := by
    letI : IsNoetherian L L := isNoetherian_of_finite
    letI : IsArtinian L L := isArtinian_of_finite
    exact Module.length_ne_top
  have hLengthNat :
      Module.length L L = ((Module.length L L).toNat : ℕ∞) :=
    ((ENat.coe_toNat_eq_self).mpr hLengthFinite).symm
  rw [hLengthNat] at hDegree
  have hDegreeNat :
      Module.finrank F L =
        (Module.length L L).toNat * Module.finrank F κ := by
    have h := congrArg ENat.toNat hDegree
    simpa only [ENat.toNat_mul, ENat.toNat_coe] using h
  have hLocalCard :
      Nat.card L = Nat.card F ^ Module.finrank F L :=
    finiteFieldAlgebra_localCard_eq_pow_finrank F A q
  have hResidueCard :
      Nat.card κ = Nat.card F ^ Module.finrank F κ :=
    Module.natCard_eq_pow_finrank
  calc
    Nat.card L = Nat.card F ^ Module.finrank F L := hLocalCard
    _ = Nat.card F ^ (Module.finrank F κ *
          (Module.length L L).toNat) := by
      rw [hDegreeNat, Nat.mul_comm]
    _ = (Nat.card F ^ Module.finrank F κ) ^
          (Module.length L L).toNat := (pow_mul _ _ _).symm
    _ = Nat.card κ ^ (Module.length L L).toNat := by
      rw [hResidueCard]

/-- Pointwise actual finite-local-ring arithmetic LOG cardinal:
log #(A_q) is local composition length times log #κ(q).
The local length is finite since A_q is a finite ring. -/
theorem finiteFieldAlgebra_localLogCard_eq_length_logResidueCard
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A]
    (q : PrimeSpectrum A) :
    Real.log (Nat.card (Localization.AtPrime q.asIdeal) : ℝ) =
      ((Module.length (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal)).toNat : ℝ) *
        Real.log (Nat.card (IsLocalRing.ResidueField
          (Localization.AtPrime q.asIdeal)) : ℝ) := by
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Algebra F (Localization.AtPrime q.asIdeal) :=
    ((algebraMap A (Localization.AtPrime q.asIdeal)).comp
      (algebraMap F A)).toAlgebra
  rw [finiteFieldAlgebra_localCard_eq_residueCard_pow_length F A q,
    Nat.cast_pow, Real.log_pow]

/-- The exact finite-local algebra mass identity, valid at all
bad-reduction fibres and with arbitrary nilpotents. This uses
the pinned canonical product over Spec(A), the real logarithmic
product theorem (all local cardinalities are NONZERO), and the
new pointwise length/residue calculation. -/
theorem finiteFieldAlgebra_logCard_eq_sum_localLengthLogResidue
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A] :
    letI : IsArtinianRing A := isArtinian_of_finite
    letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
    Real.log (Nat.card A : ℝ) =
      ∑ q : PrimeSpectrum A,
        ((Module.length (Localization.AtPrime q.asIdeal)
          (Localization.AtPrime q.asIdeal)).toNat : ℝ) *
          Real.log (Nat.card (IsLocalRing.ResidueField
            (Localization.AtPrime q.asIdeal)) : ℝ) := by
  classical
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have hNonzero (q : PrimeSpectrum A) :
      (Nat.card (Localization.AtPrime q.asIdeal) : ℝ) ≠ 0 := by
    letI : Finite (Localization.AtPrime q.asIdeal) :=
      Finite.of_surjective
        (algebraMap A (Localization.AtPrime q.asIdeal))
        (IsArtinianRing.localization_surjective
          q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal))
    exact_mod_cast (Nat.card_pos (α := Localization.AtPrime q.asIdeal)).ne'
  calc
    Real.log (Nat.card A : ℝ) =
        Real.log
          (∏ q : PrimeSpectrum A,
            (Nat.card (Localization.AtPrime q.asIdeal) : ℝ)) := by
      rw [finiteArtinian_card_eq_prod_local A]
      simp only [Nat.cast_prod]
    _ = ∑ q : PrimeSpectrum A,
          Real.log (Nat.card (Localization.AtPrime q.asIdeal) : ℝ) := by
      simpa using
        (Real.log_prod (s := Finset.univ)
          (f := fun q : PrimeSpectrum A =>
            (Nat.card (Localization.AtPrime q.asIdeal) : ℝ))
          (by intro q _; exact hNonzero q))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact finiteFieldAlgebra_localLogCard_eq_length_logResidueCard F A q

variable {K : Type*} [Field K] [NumberField K]

/-- TRUE original finite Cartier fibre: global log-cardinality
equals the nonreduced residue-weighted local Artinian sum.
The original scheme Γ(W_v) is transported to T_v by the
CANONICAL source affine-fibre isomorphism. -/
theorem originalHorizontal_actualFibre_globalLogCard_eq_sum_localLengthResidue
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
    letI : Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    originalFinitePrime_schemeResidueFinite v
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)
    letI : Finite T := originalHorizontal_fibreTensorSpecRing_finite C E v
    letI : IsArtinianRing T := isArtinian_of_finite
    letI : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
    Real.log
      (Nat.card (Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤)) : ℝ) =
      ∑ q : PrimeSpectrum T,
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
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
  letI : Finite T :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : IsArtinianRing T := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum T) := Fintype.ofFinite _
  have hCard :
      Nat.card (Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤)) = Nat.card T :=
    Nat.card_congr
      (originalHorizontal_fibreGlobalTensorIso C E
        (originalFiniteBasePrime v)).commRingCatIsoToRingEquiv.toEquiv
  rw [hCard]
  exact finiteFieldAlgebra_logCard_eq_sum_localLengthLogResidue
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)) T

/-- CONDITIONAL Faltings §2 finite H×whole-vertical-fibre identity:
the existing source arithmetic local contribution, built from
the original surface two-ideal quotient and κ(x), equals
the logarithmic norm of the ACTUAL scheme-theoretic horizontal
divisor special-fibre coordinate ring.

No callers supply lengths, cardinalities, artificial meeting
points, or numeric intersection equalities. The SINGLE remaining
predecessor hKernel is the source geometric stalk base-change
comparison, treated in a separate uncompiled ambient-stalk branch.

This is NOT the full Faltings–Riemann–Roch theorem. -/
theorem originalHorizontalVertical_actualContribution_eq_globalFibreLogCard
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
      C E v hKernel =
    Real.log
      (Nat.card (Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤)) : ℝ) := by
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
  exact (originalHorizontalVertical_actualContribution_eq_fibreTensorLocalWeightedSum
    C E v hKernel).trans
      (originalHorizontal_actualFibre_globalLogCard_eq_sum_localLengthResidue
        C E v).symm

end ArithCoh.Faltings.Calculus
