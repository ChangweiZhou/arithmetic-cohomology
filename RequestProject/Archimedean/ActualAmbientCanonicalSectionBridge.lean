import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import RequestProject.RelativeCanonical.OriginalPullbackTopSection

/-!
# The actual original ambient canonical section bridge

The bridge is defined from the original top-differential sheafification map,
the original global canonical-sheaf isomorphism, the actual geometric pullback
unit, extension of scalars, and the tilde adjunction. No coordinate frame
occurs in its definition.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ActualAmbientCanonicalSectionBridge

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

local instance originalSectionsAlgebra :
    Algebra (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

/-- The original signed wedge, formed before any scalar extension. -/
def originalSignedTopDifferential : originalTopDifferentialModule C i :=
  (-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val •
    exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
      C.dimension (originalCoordinateDifferentials C i)

/-- The actual original canonical sections of the original top differential. -/
def originalCanonicalSectionMap :
    originalTopDifferentialModule C i ⟶
      ModuleCat.of (originalChartRing C.toProjectiveFlatRelativeCurve i)
        Γ(omegaPN (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension i) :=
  topToSectionsLinear (structureMap (𝓞 K) C.dimension) C.dimension
      (standardOpen (𝓞 K) C.dimension i) ≫
    (projectiveTopDifferentialsIsoTwist (𝓞 K) C.dimension).hom.val.app
      (op (standardOpen (𝓞 K) C.dimension i))

/-- The actual projective sign is derived from the original global isomorphism. -/
theorem originalCanonicalSectionMap_signed :
    originalCanonicalSectionMap C i (originalSignedTopDifferential C i) =
      (twistChartSections (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ)) i
        le_rfl).symm 1 := by
  have h := projectiveTopDifferentialsIsoTwist_inv_topToSections
    (𝓞 K) C.dimension i
  have he := congrArg
    (fun q : omegaPN (𝓞 K) C.dimension ⟶ omegaPN (𝓞 K) C.dimension =>
      q.val.app (op (standardOpen (𝓞 K) C.dimension i))
        ((twistChartSections (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ)) i
          le_rfl).symm 1))
    (projectiveTopDifferentialsIsoTwist (𝓞 K) C.dimension).inv_hom_id
  change (projectiveTopDifferentialsIsoTwist (𝓞 K) C.dimension).hom.val.app _
      ((projectiveTopDifferentialsIsoTwist (𝓞 K) C.dimension).inv.val.app _
        ((twistChartSections (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ)) i
          le_rfl).symm 1)) = _ at he
  exact (congrArg
    ((projectiveTopDifferentialsIsoTwist (𝓞 K) C.dimension).hom.val.app
      (op (standardOpen (𝓞 K) C.dimension i))) h).symm.trans he

/-- The actual geometric map to the original projective ambient scheme. -/
abbrev originalAmbientMap :=
  refinedOriginalAmbientChartMap C σ i f ≫
    (standardOpen (𝓞 K) C.dimension i).ι

/-- The original chart contains the full image of the actual refined map. -/
theorem originalAmbientMap_top :
    ⊤ ≤ originalAmbientMap C σ i f ⁻¹ᵁ standardOpen (𝓞 K) C.dimension i := by
  simp only [originalAmbientMap, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
    Scheme.Hom.preimage_top]
  exact le_rfl

/-- The pullback section map uses precisely the already constructed actual scalar map. -/
theorem originalAmbientMap_scalar :
    canonicalSectionScalarMap (originalAmbientMap C σ i f)
        (standardOpen (𝓞 K) C.dimension i) (originalAmbientMap_top C σ i f) =
      actualOriginalChartScalarMap C σ i f := by
  unfold canonicalSectionScalarMap
  rw [factoredPullback_appLE_top]
  rfl

/-- Original top forms are pulled back by the actual geometric adjunction unit,
with the exact source-ring action used by the differential comparison. -/
def actualOriginalAmbientSectionMap :
    originalTopDifferentialModule C i ⟶
      (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
        ((moduleSpecΓFunctor (R := T)).obj
          ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
            (omegaPN (𝓞 K) C.dimension))) :=
  ModuleCat.ofHom
    (X := originalTopDifferentialModule C i)
    (Y := (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
      ((moduleSpecΓFunctor (R := T)).obj
        ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
          (omegaPN (𝓞 K) C.dimension)))) {
    toFun := fun x => canonicalPullbackSection (originalAmbientMap C σ i f)
      (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
      (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x)
    map_add' := by
      intro x y
      rw [map_add, canonicalPullbackSection_add]
    map_smul' := by
      letI : Module T Γ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
          (omegaPN (𝓞 K) C.dimension), ⊤) :=
        ((moduleSpecΓFunctor (R := T)).obj
          ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
            (omegaPN (𝓞 K) C.dimension))).isModule
      intro r x
      change canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f)
        (originalCanonicalSectionMap C i (r • x)) =
          (actualOriginalChartScalarMap C σ i f r) •
            canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x)
      rw [map_smul]
      have hs := (canonicalPullbackSectionLinear (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f)).hom.map_smul r (originalCanonicalSectionMap C i x)
      change canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f) (r • originalCanonicalSectionMap C i x) =
        (canonicalSectionScalarMap (originalAmbientMap C σ i f)
          (standardOpen (𝓞 K) C.dimension i) (originalAmbientMap_top C σ i f) r) •
            canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x) at hs
      rw [originalAmbientMap_scalar] at hs
      exact hs }

theorem actualOriginalAmbientSectionMap_apply (x : originalTopDifferentialModule C i) :
    actualOriginalAmbientSectionMap C σ i f x =
      canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x) := rfl

variable [IsOpenImmersion (Spec.map f)]

/-- Canonical comparison with the exact original source of `ambientFactorIso`. -/
def originalAmbientPullbackIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticAmbientCanonical C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) ≅
      (Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
        (omegaPN (𝓞 K) C.dimension) :=
  refinedOriginalAmbientRestrictionIso C σ i f (omegaPN (𝓞 K) C.dimension) ≪≫
    (Scheme.Modules.pullback (refinedOriginalAmbientChartMap C σ i f)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (standardOpen (𝓞 K) C.dimension i).ι).app (omegaPN (𝓞 K) C.dimension)) ≪≫
    (Scheme.Modules.pullbackComp (refinedOriginalAmbientChartMap C σ i f)
      (standardOpen (𝓞 K) C.dimension i).ι).app (omegaPN (𝓞 K) C.dimension)

/-- The actual ambient canonical bridge. The definition has no chosen frame. -/
def actualAmbientCanonicalBridge :
    tilde (actualOriginalTopDifferentialModule C σ i f) ⟶
      (complexLine C.toProjectiveFlatRelativeCurve σ
        (arithmeticAmbientCanonical C)).restrict
          (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) :=
  canonicalSectionAdjoint (originalTopDifferentialModule C i)
      ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
        (omegaPN (𝓞 K) C.dimension))
      (actualOriginalChartScalarMap C σ i f) (actualOriginalAmbientSectionMap C σ i f) ≫
    (originalAmbientPullbackIso C σ i f).inv

/-- The bridge carries each original top form to the literal pullback of its
actual original canonical section, before any frame is used to prove a formula. -/
theorem actualAmbientCanonicalBridge_one_tmul (x : originalTopDifferentialModule C i) :
    (actualAmbientCanonicalBridge C σ i f).app ⊤
      (tilde.toOpen (actualOriginalTopDifferentialModule C σ i f) ⊤
        ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
          (actualOriginalChartScalarMap C σ i f).hom] x)) =
      (originalAmbientPullbackIso C σ i f).inv.app ⊤
        (canonicalPullbackSection (originalAmbientMap C σ i f)
          (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
          (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x)) := by
  exact congrArg ((originalAmbientPullbackIso C σ i f).inv.app ⊤)
    (canonicalSectionAdjoint_one_tmul (originalTopDifferentialModule C i)
      ((Scheme.Modules.pullback (originalAmbientMap C σ i f)).obj
        (omegaPN (𝓞 K) C.dimension))
      (actualOriginalChartScalarMap C σ i f) (actualOriginalAmbientSectionMap C σ i f) x)

end ArithCoh.Archimedean.ActualAmbientCanonicalSectionBridge
