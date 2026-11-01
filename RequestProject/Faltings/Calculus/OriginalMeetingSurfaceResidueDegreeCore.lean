module

public import RequestProject.Faltings.Calculus.OriginalMeetingStalkWeightedLengthCore

/-! The actual meeting-stalk length formula uses the original surface residue
extension degree. The numerical degree comparison comes from the literal
surjective stalk map and finite-field cardinalities. Each degree retains its
native scalar action; no algebra is imposed on the original surface stalk.
No reducedness, singleton-support, or global-sections/stalk identification
is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual immersion induces a bijection of its two residue fields,
proved from the checked quotient map on the original surface stalk. -/
private theorem originalMeeting_surfaceResidue_card_eq
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    Nat.card (C.X.residueField
      (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z)) =
      Nat.card ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).residueField z) := by
  let vp := originalFiniteBasePrime v
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let m : W ⟶ C.X := originalHorizontalVerticalMeetingImmersion C E vp
  let A := C.X.presheaf.stalk (m z)
  let B := W.presheaf.stalk z
  let I : Ideal A := originalHorizontalVertical_localHorizontalIdeal C E vp z ⊔
    originalHorizontalVertical_localVerticalIdeal C E vp z
  let e : (A ⧸ I) ≃+* B :=
    originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
  have hmap (a : A) : e (Ideal.Quotient.mk I a) = (m.stalkMap z).hom a := by
    change originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
      (Ideal.Quotient.mk I a) = (m.stalkMap z).hom a
    rw [originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual_mk]
    change (((E.ι ≫ C.f).fiberι vp).stalkMap z).hom
        ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι vp z)).hom a) =
      ((((E.ι ≫ C.f).fiberι vp) ≫ E.ι).stalkMap z).hom a
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have hsurj : Function.Surjective (m.stalkMap z).hom := by
    intro b
    obtain ⟨q, rfl⟩ := e.surjective b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, (hmap a).symm⟩
  have hres : Function.Surjective (m.residueFieldMap z).hom := by
    intro c
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := B) c
    obtain ⟨a, rfl⟩ := hsurj b
    refine ⟨IsLocalRing.residue A a, ?_⟩
    change IsLocalRing.ResidueField.map (m.stalkMap z).hom
      (IsLocalRing.residue A a) = _
    exact IsLocalRing.ResidueField.map_residue _ a
  exact Nat.card_congr (RingEquiv.ofBijective (m.residueFieldMap z).hom
    ⟨(m.residueFieldMap z).hom.injective, hres⟩).toEquiv

/-- The actual finite meeting stalk has its original intersection length
weighted by the original surface residue-field degree. Both the stalk and
surface degree use their actual geometric scalar maps. -/
theorem originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_surfaceResidue_finrank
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
    let x := originalHorizontalVerticalMeetingImmersion C E vp z
    letI := originalSurfaceResidueFieldAlgebra C x
    (Module.finrank k B : ℕ∞) =
      originalHorizontalVertical_localIntersectionLength C E vp z *
        (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
          (C.X.residueField x) : ℕ∞) := by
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
  let x := originalHorizontalVerticalMeetingImmersion C E vp z
  letI := originalSurfaceResidueFieldAlgebra C x
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Finite B := originalHorizontalVerticalMeeting_stalk_finite C E v z
  letI : Finite (W.residueField z) := Finite.of_surjective
    (IsLocalRing.residue B) IsLocalRing.residue_surjective
  letI : Module.Finite k (W.residueField z) := inferInstance
  let d := Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
    (C.X.residueField x)
  have hkCard : Nat.card k = Nat.card (𝓞 K ⧸ v.asIdeal) :=
    originalFinitePrime_schemeResidueCard v
  have hsCard : Nat.card (C.X.residueField x) = Nat.card k ^ d := by
    rw [hkCard]
    exact originalHorizontalVertical_surfaceResidue_card_pow_finrank C E v z
  have hwCard : Nat.card (W.residueField z) =
      Nat.card k ^ Module.finrank k (W.residueField z) :=
    Module.natCard_eq_pow_finrank
  have hCard : Nat.card (C.X.residueField x) = Nat.card (W.residueField z) :=
    originalMeeting_surfaceResidue_card_eq C E v z
  have hne : Nat.card k ≠ 1 := by
    intro h
    exact zero_ne_one ((Nat.card_eq_one_iff_unique.mp h).1.elim (0 : k) 1)
  have hq : 2 ≤ Nat.card k := Nat.succ_le_of_lt
    (lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.card_pos (α := k))) hne.symm)
  have hdegree : Module.finrank k (W.residueField z) = d :=
    (Nat.pow_right_injective hq (hsCard.symm.trans (hCard.trans hwCard))).symm
  have hLength :=
    originalHorizontalVerticalMeeting_stalk_finrank_eq_localLength_mul_residue_finrank
      C E v z
  change (Module.finrank k B : ℕ∞) =
    originalHorizontalVertical_localIntersectionLength C E vp z * (d : ℕ∞)
  calc
    (Module.finrank k B : ℕ∞) =
        originalHorizontalVertical_localIntersectionLength C E vp z *
          (Module.finrank k (W.residueField z) : ℕ∞) := hLength
    _ = _ := by rw [hdegree]

end ArithCoh.Faltings.Calculus
