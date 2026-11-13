module

public import RequestProject.Faltings.Calculus.FiniteLocalAlgebraLengthCore
public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalLength
public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalResidueFields
public import RequestProject.BaseLinear.SchemeActionCore
public import Mathlib.Algebra.Module.Submodule.Map

/-! The actual horizontal–vertical meeting stalk has dimension equal to its
original surface-intersection length times its intrinsic residue degree.
The scalar action comes from the actual finite-fibre structure map followed
by the global-section germ. No residue-field action is put on the original
surface stalk, and no global-sections/stalk identification is asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- A genuine quotient equivalence preserves length through its surjective
scalar map, without requiring an algebra over any auxiliary field. -/
private theorem quotient_length_eq_self_of_ringEquiv
    {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (e : (A ⧸ I) ≃+* B) :
    Module.length A (A ⧸ I) = Module.length B B := by
  let f : A →+* B := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  letI : RingHomSurjective f := ⟨hf⟩
  let g : (A ⧸ I) →ₛₗ[f] B :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := by
        intro a q
        change e ((Ideal.Quotient.mk I a) * q) =
          e (Ideal.Quotient.mk I a) * e q
        exact e.map_mul _ _ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective g e.bijective)]

variable {K : Type} [Field K] [NumberField K]

/-- The independent dimension of the actual finite meeting stalk equals the
original local intersection length weighted by the degree of that stalk's
actual residue field, for the literal arithmetic residue-field action. -/
theorem originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_residue_finrank
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    let vp := originalFiniteBasePrime v
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let B := W.presheaf.stalk z
    let π : W ⟶ Spec k :=
      (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
    let ρ : k →+* B :=
      (W.presheaf.germ ⊤ z (by trivial)).hom.comp (baseHom π)
    letI : Algebra k B := ρ.toAlgebra
    letI : Algebra k (W.residueField z) :=
      inferInstanceAs (Algebra k (IsLocalRing.ResidueField B))
    (Module.finrank k B : ℕ∞) =
      originalHorizontalVertical_localIntersectionLength C E vp z *
        (Module.finrank k (W.residueField z) : ℕ∞) := by
  let vp := originalFiniteBasePrime v
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let B := W.presheaf.stalk z
  let π : W ⟶ Spec k :=
    (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
  let ρ : k →+* B :=
    (W.presheaf.germ ⊤ z (by trivial)).hom.comp (baseHom π)
  letI : Algebra k B := ρ.toAlgebra
  letI : Algebra k (W.residueField z) :=
    inferInstanceAs (Algebra k (IsLocalRing.ResidueField B))
  letI : Finite B := originalHorizontalVerticalMeeting_stalk_finite C E v z
  letI : Module.Finite k B := inferInstance
  let A := C.X.presheaf.stalk
    (originalHorizontalVerticalMeetingImmersion C E vp z)
  let I : Ideal A := originalHorizontalVertical_localHorizontalIdeal C E vp z ⊔
    originalHorizontalVertical_localVerticalIdeal C E vp z
  let e : (A ⧸ I) ≃+* B :=
    originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
  have hLength : originalHorizontalVertical_localIntersectionLength C E vp z =
      Module.length B B := quotient_length_eq_self_of_ringEquiv I e
  change (Module.finrank k B : ℕ∞) =
    originalHorizontalVertical_localIntersectionLength C E vp z *
      (Module.finrank k (IsLocalRing.ResidueField B) : ℕ∞)
  rw [hLength]
  exact finiteLocalAlgebra_finrank_eq_length_mul_residue_finrank k B

end ArithCoh.Faltings.Calculus

