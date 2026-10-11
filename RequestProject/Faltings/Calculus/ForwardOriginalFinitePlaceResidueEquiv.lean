import RequestProject.Faltings.Calculus.ForwardOriginalHorizontalAffineFinite
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Faltings 1984 forward §2: the ACTUAL finite-place residue field is O_K/v

The source finite-fibre geometry uses TWO types:
  (1) (Spec O_K).residueField(v), intrinsic to the SCHEME,
  (2) O_K / v, the residue quotient used for the arithmetic
      log cardinality and in the existing tensor-fibre formula.

They have to be identified genuinely; a variable `hCard`
asserting their cardinalities agree is not an acceptable
replacement for this identification.

Mathlib's pinned results provide precisely the constituents:

- `Scheme.Spec.residueFieldIso`: the actual scheme residue
  field agrees with `v.asIdeal.ResidueField`;
- `Ideal.bijective_algebraMap_quotient_residueField`: for
  MAXIMAL v the algebra map `O_K/v → v.ResidueField` is
  bijective; no separate finite-degree hypothesis;
- the number-field maximal ideal quotient `O_K/v` is finite.

This file composes the ACTUAL ring equivalences and derives
finiteness and equality of Nat.card. It neither assumes a
field-isomorphism nor duplicates Dedekind factorization.

This removes the residue-field TYPE / CARDINALITY ambiguity
before the source scheme-theoretic vertical-fibre affine
presentation is constructed.

No surface intersection number, Green norm, RR or Noether
formula is an input. Source-level Lean draft; kernel check
still pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual field `O_K/v` is canonically ring-equivalent
to the original maximal ideal's localized residue field.
The map is the PINNED quotient-to-residue algebra map. -/
noncomputable def originalFinitePrime_quotResidueEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* v.asIdeal.ResidueField := by
  letI : (v.asIdeal).IsMaximal := v.isMaximal
  exact RingEquiv.ofBijective
    (algebraMap (𝓞 K ⧸ v.asIdeal) v.asIdeal.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)

/-- The ACTUAL base scheme's residue field at a finite
prime is O_K/v, by Mathlib's existing scheme residue isomorphism
and the preceding maximal-ideal quotient equivalence. -/
noncomputable def originalFinitePrime_schemeResidueEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v) ≃+*
      (𝓞 K ⧸ v.asIdeal) :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
      (originalFiniteBasePrime v)).commRingCatIsoToRingEquiv.trans
    (originalFinitePrime_quotResidueEquiv v).symm

/-- The original scheme residue field at any nonzero base
prime is a FINITE SET, derived rather than passed by a
residue-cardinality or field-degree hypothesis. -/
theorem originalFinitePrime_schemeResidueFinite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)) := by
  letI : (v.asIdeal).IsMaximal := v.isMaximal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := inferInstance
  exact Finite.of_surjective
    (originalFinitePrime_schemeResidueEquiv v).symm
    (originalFinitePrime_schemeResidueEquiv v).symm.surjective

/-- No fictitious `hCard`: the original intrinsic scheme
residue field has EXACTLY the same finite cardinality as the
original number-field ideal quotient. -/
theorem originalFinitePrime_schemeResidueCard
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) =
      Nat.card (𝓞 K ⧸ v.asIdeal) := by
  exact Nat.card_congr (originalFinitePrime_schemeResidueEquiv v).toEquiv

end ArithCoh.Faltings.Calculus
