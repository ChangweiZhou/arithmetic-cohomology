import RequestProject.Faltings.Calculus.ForwardFiniteLocalLengthResidueDegree
import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalDegreeSum
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.Finiteness

/-!
# Faltings 1984 §2: genuine finite-fibre local degree = length * residue degree

The previous Faltings source constructed the *actual* original
finite-flat horizontal divisor fibre W_v as Spec(T_v), with
  T_v = Γ(E.D, ⊤) ⊗[O_K] κ(v).
It also defined, for every true prime q of T_v, its local
vector-space degree over κ(v).

ForwardFiniteLocalLengthResidueDegree proves the previously missing
finite-length restriction-of-scalars law in PINNED Mathlib, using
a composition series rather than a new unproved normalization.

Here we specialize the law first to ANY finite F-algebra A at its
TRUE prime localization A_q, then to the original fibre algebra T_v.
The exact pointwise identity is

  dim_F A_q
    = length_(A_q)(A_q) * [κ(q) : F],

with arithmetic multiplicity given by an actual local-ring module
length. This holds for nonreduced fibres and arbitrary residue
degree; both are essential for Faltings' §2 arithmetic intersection.

This is the missing local algebra bridge from the parallel
finite-fibre mass producer. Identifying that local-ring length
with the original SURFACE quotient
  length_(O_X,x) O_X,x/(I_H+I_v)
still depends on the canonical fibre-stalk kernel comparison in
the separate ambient-stalk branch, and must NOT be asserted here.

Source-only Lean WIP: the pinned Lean compiler/kernel checks have
not been run. No Faltings RR/Noether theorem is claimed.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory IsLocalRing
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

/-- At any real prime q of a finite commutative F-algebra A,
the F-dimension of the ACTUAL local algebra A_q is its
composition length multiplied by the dimension of its
actual residue-field extension. No reducedness hypothesis. -/
theorem finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A]
    (q : PrimeSpectrum A) :
    (finiteAlgebra_localFinrank F A q : ℕ∞) =
      Module.length
        (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal) *
      (Module.finrank F
        (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) := by
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Algebra F (Localization.AtPrime q.asIdeal) :=
    ((algebraMap A (Localization.AtPrime q.asIdeal)).comp
      (algebraMap F A)).toAlgebra
  letI : Finite (Localization.AtPrime q.asIdeal) :=
    Finite.of_surjective
      (algebraMap A (Localization.AtPrime q.asIdeal))
      (IsArtinianRing.localization_surjective
        q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal))
  change
    (Module.finrank F (Localization.AtPrime q.asIdeal) : ℕ∞) =
      Module.length (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal) *
      (Module.finrank F
        (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞)
  exact finiteFieldLocalAlgebra_finrank_eq_length_mul_residueFinrank
    F (Localization.AtPrime q.asIdeal)

/-- Source-specific specialization at every TRUE point of the
scheme-theoretic fibre of the ORIGINAL DRR horizontal Cartier
divisor. The two algebra structures and all finite instances
come from the existing finite morphism E.D -> Spec O_K.
The resulting formula contains the original residue field
κ(v) and the true local fibre residue κ(q). -/
theorem originalHorizontal_fibreTensor_localDegree_eq_lengthResidueDegree
    {K : Type*} [Field K] [NumberField K]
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
    ∀ q : PrimeSpectrum
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
      (finiteAlgebra_localFinrank
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) q : ℕ∞) =
        Module.length
          (Localization.AtPrime q.asIdeal)
          (Localization.AtPrime q.asIdeal) *
        (Module.finrank
          ((Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))
          (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) := by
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
  intro q
  exact finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))
    (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) q

end ArithCoh.Faltings.Calculus
