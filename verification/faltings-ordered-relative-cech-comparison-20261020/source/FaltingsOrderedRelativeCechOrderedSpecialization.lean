import FaltingsOrderedRelativeCechBaseNaturality
import FaltingsComplexFibreCanonicalOpenSys
import FaltingsRelativeRectangleOpenSys

/-!
# Canonical ordered-family Čech chain comparison

The finite cover is constructed from the original canonical projective embedding.
The coefficient is the original line module, its quasicoherence is derived from
its rank-one frames, and all ordered parameters, including collisions and r=0,
are retained. No relative cohomology model or determinant comparison is supplied.
-/
noncomputable section
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion ArithCoh.PNSerre
open scoped TensorProduct
namespace ArithCoh.Archimedean.OrderedFamily
open H1BaseChange
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private theorem orderedCech_affineQuasicoherent
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    (E.restrict (complexFibreCanonicalOpenSys_isAffine C σ hI).fromSpec).IsQuasicoherent := by
  let hU := complexFibreCanonicalOpenSys_isAffine C σ hI
  haveI : ((Scheme.Modules.pullback hU.fromSpec).obj E).IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne hU.fromSpec E hE)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(complexFibre C σ,
    (complexFibreCanonicalOpenSys C σ).O I)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E).symm inferInstance

/-- The actual canonical rectangle intersection system on the ordered total space. -/
def orderedCechOpenSys (r : ℕ) (V : (orderedParameters C σ r).left.Opens) :=
  RelativeCech.rectangleOpenSys (complexFibreMap C σ) (orderedParameters C σ r).hom
    (complexFibreCanonicalOpenSys C σ) V

/-- Its augmentation is the whole inverse image of the base open, not an
affine substitute for the proper curve. -/
theorem orderedCechOpenSys_empty (r : ℕ) (V : (orderedParameters C σ r).left.Opens) :
    (orderedCechOpenSys C σ r V).O ∅ = orderedProjection C σ r ⁻¹ᵁ V :=
  RelativeCech.rectangleOpenSys_empty (complexFibreMap C σ) (orderedParameters C σ r).hom
    (complexFibreCanonicalOpenSys C σ) (complexFibreCanonicalOpenSys_empty C σ) V

/-- The actual canonical rectangles cover the full inverse image of V. -/
theorem orderedCechOpenSys_cov (r : ℕ) (V : (orderedParameters C σ r).left.Opens) :
    (orderedCechOpenSys C σ r V).O ∅ ≤ ⨆ i, (orderedCechOpenSys C σ r V).O {i} :=
  RelativeCech.rectangleOpenSys_cov (complexFibreMap C σ) (orderedParameters C σ r).hom
    (complexFibreCanonicalOpenSys C σ) (complexFibreCanonicalOpenSys_cov C σ) V

/-- Every nonempty intersection is genuinely affine when V is affine. -/
theorem orderedCechOpenSys_isAffine (r : ℕ) (V : (orderedParameters C σ r).left.Opens)
    (hV : IsAffineOpen V) {I : Finset (Fin (C.dimension+1))} (hI : I.Nonempty) :
    IsAffineOpen ((orderedCechOpenSys C σ r V).O I) :=
  RelativeCech.rectangleOpenSys_isAffine (complexFibreMap C σ) (orderedParameters C σ r).hom
    (complexFibreCanonicalOpenSys C σ)
    (fun _ hJ => complexFibreCanonicalOpenSys_isAffine C σ hJ) V hV hI

/-- Original curve Čech term on the constructed finite standard cover. -/
abbrev orderedCechCurveTerm (E : (complexFibre C σ).Modules) (q : ℕ) :=
  concentratedCochains (RelativeCech.curveSystem (complexFibreMap C σ) E
    (complexFibreCanonicalOpenSys C σ)) (q+1)

/-- Actual ordered-total rectangle Čech term, with its projection-ring action. -/
abbrev orderedCechRectangleTerm (r : ℕ) (E : (complexFibre C σ).Modules)
    (V : (orderedParameters C σ r).left.Opens) (q : ℕ) :=
  concentratedCochains (RelativeCech.rectangleSystem (complexFibreMap C σ)
    (orderedParameters C σ r).hom E (complexFibreCanonicalOpenSys C σ) V) (q+1)

/-- The actual degreewise ordered comparison requires no supplied cover,
quasicoherence or relative-model datum. -/
def orderedCechTensorEquiv (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) (q : ℕ) :
    letI : Algebra ℂ Γ((orderedParameters C σ r).left,V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    Γ((orderedParameters C σ r).left,V) ⊗[ℂ] orderedCechCurveTerm C σ E q ≃ₗ[Γ((orderedParameters C σ r).left,V)]
      orderedCechRectangleTerm C σ r E V q :=
  RelativeCech.cochainTensorEquiv (complexFibreMap C σ) (orderedParameters C σ r).hom E
    (complexFibreCanonicalOpenSys C σ)
    (fun _ hI => complexFibreCanonicalOpenSys_isAffine C σ hI)
    (orderedCech_affineQuasicoherent C σ E hE) V hV q

/-- The standard scalar extension of the canonical curve Čech complex is
isomorphic as a complex to the genuine ordered rectangle complex. -/
def orderedCechComplexIso (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) :
    letI : Algebra ℂ Γ((orderedParameters C σ r).left,V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    ((ModuleCat.extendScalars (algebraMap ℂ Γ((orderedParameters C σ r).left,V))).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj
        (systemCechComplex (RelativeCech.curveSystem (complexFibreMap C σ) E
          (complexFibreCanonicalOpenSys C σ))) ≅
      systemCechComplex (RelativeCech.rectangleSystem (complexFibreMap C σ)
        (orderedParameters C σ r).hom E (complexFibreCanonicalOpenSys C σ) V) :=
  RelativeCech.cechComplexIso (complexFibreMap C σ) (orderedParameters C σ r).hom E
    (complexFibreCanonicalOpenSys C σ)
    (fun _ hI => complexFibreCanonicalOpenSys_isAffine C σ hI)
    (orderedCech_affineQuasicoherent C σ E hE) V hV

/-- On each actual nonempty intersection the ordered comparison is the
projection scalar times restriction of the SAME original pullback-unit section. -/
theorem orderedCechTensorEquiv_tmul_apply (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) (q : ℕ)
    (a : Γ((orderedParameters C σ r).left,V)) (c : orderedCechCurveTerm C σ E q)
    (I : Finset (Fin (C.dimension+1))) (hI : I.card = q+1) :
    letI : Algebra ℂ Γ((orderedParameters C σ r).left,V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    (orderedCechTensorEquiv C σ r E hE V hV q (a ⊗ₜ[ℂ] c)).val I =
      ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r ((complexFibreCanonicalOpenSys C σ).O I) V) inf_le_right a) •
        (orderedCoefficient C σ r E).presheaf.map
          (homOfLE (show orderedRectangle C σ r ((complexFibreCanonicalOpenSys C σ).O I) V ≤
            pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom ⁻¹ᵁ
              (complexFibreCanonicalOpenSys C σ).O I from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)).unit.app E).app
              ((complexFibreCanonicalOpenSys C σ).O I) (c.val I)) := by
  letI : Algebra ℂ Γ((orderedParameters C σ r).left,V) :=
    (orderedParameters C σ r).hom.sectionsAlgebra V
  refine (RelativeCech.cochainTensorEquiv_tmul_apply (complexFibreMap C σ)
    (orderedParameters C σ r).hom E (complexFibreCanonicalOpenSys C σ)
    (fun _ hJ => complexFibreCanonicalOpenSys_isAffine C σ hJ)
    (orderedCech_affineQuasicoherent C σ E hE) V hV q a c I hI).trans ?_
  have hn : I.Nonempty := Finset.card_pos.mp (by omega)
  haveI := orderedCech_affineQuasicoherent C σ E hE I hn
  exact RelativeRectangle.tensorModuleEquiv_tmul (complexFibreMap C σ)
    (orderedParameters C σ r).hom E ((complexFibreCanonicalOpenSys C σ).O I)
    (complexFibreCanonicalOpenSys_isAffine C σ hn) V hV a (c.val I)

/-- The constructed ordered comparison commutes with actual affine-base
restriction, not with an independently chosen cohomology identification. -/
theorem orderedCechTensorEquiv_restrict_base (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    {V' V : (orderedParameters C σ r).left.Opens} (h : V' ≤ V)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (q : ℕ) :
    letI : Algebra ℂ Γ((orderedParameters C σ r).left,V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    letI : Algebra ℂ Γ((orderedParameters C σ r).left,V') :=
      (orderedParameters C σ r).hom.sectionsAlgebra V'
    ∀ t : Γ((orderedParameters C σ r).left,V) ⊗[ℂ] orderedCechCurveTerm C σ E q,
      RelativeCech.baseRestriction (complexFibreMap C σ) (orderedParameters C σ r).hom E
          (complexFibreCanonicalOpenSys C σ) h q (orderedCechTensorEquiv C σ r E hE V hV q t) =
        orderedCechTensorEquiv C σ r E hE V' hV' q
          (TensorProduct.map (affineSectionRestrictionAlgHom
            (R := ℂ) (X := (orderedParameters C σ r).left) (orderedParameters C σ r).hom h).toLinearMap
            (LinearMap.id : orderedCechCurveTerm C σ E q →ₗ[ℂ] orderedCechCurveTerm C σ E q) t) :=
  RelativeCech.cochainTensorEquiv_restrict_base (complexFibreMap C σ) (orderedParameters C σ r).hom E
    (complexFibreCanonicalOpenSys C σ)
    (fun _ hI => complexFibreCanonicalOpenSys_isAffine C σ hI)
    (orderedCech_affineQuasicoherent C σ E hE) h hV hV' q

end ArithCoh.Archimedean.OrderedFamily
