import RequestProject.Faltings.Calculus.ForwardOriginalFinitePlaceResidueEquiv
import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Faltings 1984 §2: the REAL base residue EVALUATION has kernel v

For a nonzero number-field prime v, the previous forward source
constructed a ring equivalence

   κ_Spec(O_K)(v) ≃+* O_K/v,

but did NOT record that this equivalence is compatible with
the ORIGINAL base evaluation ring map

   g_v : O_K →+* κ_Spec(O_K)(v).

This compatibility matters: the ideal defining the true
vertical scheme-theoretic fibre is `ker g_v`, so a ring
equivalence without the correct map cannot justify
the tensor-base-change kernel.

This file uses the PINNED
`Scheme.Spec.algebraMap_residueFieldIso_inv` theorem to
identify g_v as the composite of the original
ideal-residue algebra map and the actual Spec residue iso.

Consequently it derives:
   ker g_v = v.asIdeal;
   g_v is surjective for a nonzero (hence maximal) v;
   the corresponding quotient ring map
     O_K/v →+* κ_Spec(O_K)(v)
   is a CANONICAL ring equivalence compatible with g_v.

No artificial residue-degree-one premise: this is an
identity at the BASE finite prime, not at a surface
closed point x with possibly nontrivial κ(x)/κ(v).

No hCard, hKernel, intersection multiplicity, Green norm,
RR, Hodge or Noether assumption is used.
Narrow Lean source; compiler/kernel verification pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual base residue evaluation is the original ideal
residue map, followed by the pinned Spec residue isomorphism.
This is the functorial map statement missing from a bare
ring equivalence κ(v) ≃ O_K/v. -/
theorem originalFinitePrime_baseResidueRingHom_eq
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    originalBaseSchemeResidueRingHom (originalFiniteBasePrime v) =
      (Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
        (originalFiniteBasePrime v)).inv.hom.comp
        (algebraMap (𝓞 K) v.asIdeal.ResidueField) := by
  have h := Scheme.Spec.algebraMap_residueFieldIso_inv
    (CommRingCat.of (𝓞 K)) (originalFiniteBasePrime v)
  change
    ((Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
      (originalFiniteBasePrime v)).inv.hom).comp
        (algebraMap (𝓞 K) v.asIdeal.ResidueField) =
      originalBaseSchemeResidueRingHom (originalFiniteBasePrime v) at h
  exact h.symm

/-- The original finite-place base map O_K→κ(v) kills PRECISELY
the actual nonzero prime v, not an arbitrarily chosen
section or a numeric base-degree certificate. -/
theorem originalFinitePrime_baseResidueRingHom_ker
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    RingHom.ker (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)) = v.asIdeal := by
  rw [originalFinitePrime_baseResidueRingHom_eq]
  let e := (Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
    (originalFiniteBasePrime v)).symm.commRingCatIsoToRingEquiv
  change RingHom.ker (e.toRingHom.comp
    (algebraMap (𝓞 K) v.asIdeal.ResidueField)) = _
  rw [RingHom.ker_equiv_comp]
  exact Ideal.ker_algebraMap_residueField v.asIdeal

/-- The original finite-prime base residue evaluation is
SURJECTIVE because v is maximal; this is derived from the
actual number-field residue quotient and the Spec iso, not
assumed as a finite-field or scheme-fibre property. -/
theorem originalFinitePrime_baseResidueRingHom_surjective
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)) := by
  letI : (v.asIdeal).IsMaximal := v.isMaximal
  rw [originalFinitePrime_baseResidueRingHom_eq]
  exact (Scheme.Spec.residueFieldIso (CommRingCat.of (𝓞 K))
    (originalFiniteBasePrime v)).symm.commRingCatIsoToRingEquiv.surjective.comp
      (Ideal.algebraMap_residueField_surjective v.asIdeal)

/-- The actual number-field finite-place residue field is
the CANONICAL QUOTIENT by the kernel of g_v. This equivalence
comes from the FIRST ISOMORPHISM theorem and the two preceding
original scheme-evaluation statements, not a chosen field map. -/
noncomputable def originalFinitePrime_baseResidueQuotientEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v) := by
  have hKer :
      RingHom.ker (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)) = v.asIdeal :=
    originalFinitePrime_baseResidueRingHom_ker v
  let f := originalBaseSchemeResidueRingHom (originalFiniteBasePrime v)
  let e : (𝓞 K ⧸ RingHom.ker f) ≃+*
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v) :=
    RingHom.quotientKerEquivOfSurjective
      (originalFinitePrime_baseResidueRingHom_surjective v)
  exact (Ideal.quotEquivOfEq hKer.symm).trans e

end ArithCoh.Faltings.Calculus
