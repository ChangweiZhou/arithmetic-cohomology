module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.FieldTheory.Finiteness


/-! Existing original finite-place and scheme-residue declarations,
with their actual maps and complete proof bodies preserved. -/
@[expose] public noncomputable section
set_option autoImplicit false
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
  letI : Finite (𝓞 K ⧸ v.asIdeal) :=
    v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  exact Finite.of_surjective
    (originalFinitePrime_schemeResidueEquiv v).symm
    (originalFinitePrime_schemeResidueEquiv v).symm.surjective

end ArithCoh.Faltings.Calculus
