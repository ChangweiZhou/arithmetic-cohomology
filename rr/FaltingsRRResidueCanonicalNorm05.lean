import FaltingsRRResidueCanonicalNorm04
import FaltingsRRActualFrozenPacketOmegaUnit
import FaltingsRROriginalNormalizedAdjunctionScalarLift

/-!
# Residue norm on `omegaAdj`: chart-independence, part V (intrinsic frame)

`omegaAdjComplexFrame C σ i k` is the original arithmetic frame `sN ⊗ sO` of
`omegaAdj` on the common frame open `(k,i)`, pulled back to the complex fibre; it
involves no refinement datum. For every refinement `(f,g)` with the same `(k,i)`,
the packet unit section is its restriction (`actualRRFrozenPacketOmegaUnitSection_eq_frame`);
for the principal refinements it is the chart generator of the explicit
differential `frameDifferential` (`packetUnit_eq_refinedGenerator`), so
`actualSectionDifferentialEquiv_frame` computes the adjunction map on the intrinsic
frame. Chart independence for fixed `(k,i)` is thereby reduced to the equality of
the images of `frameDifferential` in `Ω[Γ(W)]` for two refinements.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Faltings.ResidueCanonicalNorm

theorem modules_iso_inv_hom_app {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) (z : Γ(M, U)) : e.inv.app U (e.hom.app U z) = z :=
  congrArg (fun q => q.app U z) e.hom_inv_id

theorem tilde_mapIso_toOpen {R : CommRingCat.{0}} {M N : ModuleCat.{0} R} (e : M ≅ N)
    (U : (Spec R).Opens) (x : M) :
    ((tilde.functor R).mapIso e).hom.app U (tilde.toOpen M U x) = tilde.toOpen N U (e.hom x) :=
  congrArg (fun t => t x) (tilde.toOpen_map_app (R := R) (M := M) (N := N) e.hom U)

theorem presheaf_map_map_eq' {Y : Scheme.{0}} (N : Y.Modules) {U V Z : Y.Opens}
    (a : V ⟶ U) (b : Z ⟶ V) (c : Z ⟶ U) (t : Γ(N, U)) :
    N.presheaf.map b.op (N.presheaf.map a.op t) = N.presheaf.map c.op t := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

open ArithCoh.Archimedean.H1BaseChange in
/-- Restricting a pulled-back unit section along an open immersion `j` is the
restriction of the unit section of the pullback along `π`. -/
theorem restrictPullbackComp_inv_unitTop {Y Z X' : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (π : Z ⟶ X') (N : X'.Modules) (V : X'.Opens) (hV : ⊤ ≤ (j ≫ π) ⁻¹ᵁ V) (s : Γ(N, V))
    (hle : j ''ᵁ ⊤ ≤ π ⁻¹ᵁ V) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback π).obj N) ≪≫
        (Scheme.Modules.pullbackComp j π).app N).inv.app ⊤ (unitTop (j ≫ π) N V hV s) =
      ((Scheme.Modules.pullback π).obj N).presheaf.map (homOfLE hle).op
        (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app N).app V s) := by
  rw [Iso.trans_inv, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_inv,
    Iso.app_inv]
  refine Eq.trans (congrArg (fun z => ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
    ((Scheme.Modules.pullback π).obj N)).app ⊤ z) (unitTop_comp j π N V hV s)) ?_
  unfold unitTop
  set P := (Scheme.Modules.pullback π).obj N
  set t := ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app N).app V s
  have hn : ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app P).app ⊤
      (((Scheme.Modules.pullback j).obj P).presheaf.map (homOfLE hV).op
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app P).app (π ⁻¹ᵁ V) t)) =
      (P.restrict j).presheaf.map (homOfLE hV).op
        (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app P).app (j ⁻¹ᵁ (π ⁻¹ᵁ V))
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app P).app (π ⁻¹ᵁ V) t)) := by
    have := congrArg (fun z => z (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app P).app
      (π ⁻¹ᵁ V) t))
      (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app P).mapPresheaf.naturality
        (homOfLE hV).op)
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  beta_reduce
  refine hn.trans ?_
  rw [ArithCoh.Archimedean.originalRestrictPullback_unit_section]
  exact presheaf_map_map_eq' P _ _ _ t

section Packet

open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension+1)) {S T : CommRingCat}
  (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
  [IsOpenImmersion (Spec.map (f ≫ g))]
  (k : C.regularImmersion.ι) (b : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)

/-- The original arithmetic frame of `omegaAdj` on the common frame open `(k,i)`,
pulled back to the complex fibre. It is intrinsic: no refinement datum enters. -/
def omegaAdjComplexFrame :
    Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),
      complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
        OriginalAdjunctionTensorCover.originalTensorCover C (k, i)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
      (complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app (omegaAdj C)).app
    (OriginalAdjunctionTensorCover.originalTensorCover C (k, i))
    (sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C)
      (OriginalAdjunctionTensorCover.originalTensorCover C (k, i))
      (((OriginalAdjunctionTensorCover.normalCoordinates C (k, i)).e
          (OriginalAdjunctionTensorCover.originalTensorCover C (k, i)) le_rfl).symm 1 ⊗ₜ[Γ(C.X,
        OriginalAdjunctionTensorCover.originalTensorCover C (k, i))]
        ((OriginalAdjunctionTensorCover.ambientCoordinates C (k, i)).e
          (OriginalAdjunctionTensorCover.originalTensorCover C (k, i)) le_rfl).symm 1))

include h in
theorem refinedChart_image_le_frameCover :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ''ᵁ ⊤ ≤
      complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
        OriginalAdjunctionTensorCover.originalTensorCover C (k, i) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  rintro _ ⟨y, rfl⟩
  exact actualRRFrozenPacketOmegaUnit_mem C σ i f g k b h (show y ∈ (⊤ : (Spec T).Opens) from trivial)

/-- The packet unit section of a refined adjunction chart is the restriction of the
intrinsic frame `omegaAdjComplexFrame` (for every refinement with the same `(k,i)`). -/
theorem actualRRFrozenPacketOmegaUnitSection_eq_frame :
    actualRRFrozenPacketOmegaUnitSection C σ i f g k b h =
      (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
        (homOfLE (refinedChart_image_le_frameCover C σ i f g k b h)).op
        (omegaAdjComplexFrame C σ i k) := by
  rw [actualRRFrozenPacketOmegaUnitSection_original]
  exact restrictPullbackComp_inv_unitTop
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g))
    (complexFibreι C.toProjectiveFlatRelativeCurve σ) (omegaAdj C) _ _ _ _

end Packet

section FrameValue

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

attribute [-instance] OreLocalization.instSMulOfIsScalarTower

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction

/-- The normalized adjunction value of the frame generator, in Kähler differentials
of the refined ring. -/
abbrev frameDifferential : KaehlerDifferential ℂ (localizedRing C σ i a r) :=
  principalKaehlerReceiverEquiv C σ i a r
    (normalizedNestedAdjunction C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)
      k b h hSmooth q
      (originalRRNormalGenerator C σ i _ _ k b h ⊗ₜ[localizedRing C σ i a r]
        ((-1 : localizedRing C σ i a r) ^ i.val • exteriorPower.ιMulti _ C.dimension
          (nestedAmbientBasis C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))))

/-- The packet unit section of the refined chart is the chart generator of its
explicit adjunction value. -/
theorem packetUnit_eq_refinedGenerator :
    actualRRFrozenPacketOmegaUnitSection C σ i (principalRestriction C σ i a)
        (localizationMap C σ i a r) k b h =
      refinedGenerator C σ i a r k b h hSmooth q (frameDifferential C σ i a r k b h hSmooth q) := by
  unfold refinedGenerator chartGenerator
  have hJ : (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q).hom.app ⊤
      (actualRRFrozenPacketOmegaUnitSection C σ i (principalRestriction C σ i a)
        (localizationMap C σ i a r) k b h) =
      tilde.toOpen (principalDifferentialModule C σ i a r) ⊤
        (frameDifferential C σ i a r k b h hSmooth q) := by
    simp only [originalPrincipalAdjunctionIso, originalNormalizedAdjunctionIso, Iso.trans_hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [actualRRFrozenPacketOmegaUnitSection_nested]
    erw [tilde_mapIso_toOpen, tilde_mapIso_toOpen]
    rfl
  rw [← hJ]
  exact (modules_iso_inv_hom_app _ ⊤ _).symm

/-- **Reduction of chart independence to an explicit differential.** On any common
open `W` inside the frame open `(k,i)`, the actual section differential map sends
the intrinsic frame `omegaAdjComplexFrame` to the image of the explicit
differential `frameDifferential`. -/
theorem actualSectionDifferentialEquiv_frame
    (hWV : W ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ
      OriginalAdjunctionTensorCover.originalTensorCover C (k, i)) :
    letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      (commonRefinementRingMap _ W hW hRange).hom.toAlgebra
    letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      commonRefinementScalarTower _ W hW hRange
        (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
        ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
          (homOfLE hWV).op (omegaAdjComplexFrame C σ i k)) =
      KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
        Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)
        (frameDifferential C σ i a r k b h hSmooth q) := by
  have hres : (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
        (homOfLE hWV).op (omegaAdjComplexFrame C σ i k) =
      (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
        (homOfLE (refinedRange_le_image_top C σ i a r W hRange)).op
        (actualRRFrozenPacketOmegaUnitSection C σ i (principalRestriction C σ i a)
          (localizationMap C σ i a r) k b h) := by
    rw [actualRRFrozenPacketOmegaUnitSection_eq_frame, presheaf_map_map_eq']
  rw [hres, packetUnit_eq_refinedGenerator C σ i a r k b h hSmooth q]
  exact actualSectionDifferentialEquiv_generator C σ i a r k b h hSmooth q W hW hRange _

end FrameValue

end ArithCoh.Faltings.ResidueCanonicalNorm
