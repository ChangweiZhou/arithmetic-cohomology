module

public import RequestProject.Faltings.Calculus.OriginalHorizontalMeetingAffineKernelCore
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import RequestProject.RelativeCanonical.AffinePullback

/-! Actual local rank-one frames for the horizontal meeting ideal on the full fibre.
The affine comparison uses the literal native kernel and the original section map.
Frames are constructed on inverse images of affine surface opens; no global gluing,
residue-field flatness, reducedness or replacement of the meeting scheme is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- On the actual affine chart, the meeting ideal agrees with pullback of
its original horizontal ideal. This local comparison requires no gluing. -/
private def meetingIdealAffinePullbackIso
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen ((C.f.fiberι v) ⁻¹ᵁ U)) :
    (immersionIdealSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)).restrict hV.fromSpec ≅
      ((Scheme.Modules.pullback (C.f.fiberι v)).obj
        (immersionIdealSheaf E.ι)).restrict hV.fromSpec := by
  let j := C.f.fiberι v
  let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
  let V := j ⁻¹ᵁ U
  let I := immersionIdealSheaf E.ι
  let M := immersionIdealSheaf m
  let G := (Scheme.Modules.pullback j).obj I
  haveI : IsClosedImmersion m :=
    MorphismProperty.of_isPullback
      (originalHorizontalVerticalMeeting_isPullback C E v)
      (inferInstance : IsClosedImmersion E.ι)
  haveI := immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion m
  haveI := immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion E.ι
  let S := Γ(C.X, U)
  let B := Γ(C.f.fiber v, V)
  let φ : S ⟶ B := j.app U
  let N := ModuleCat.of S (RingHom.ker (E.ι.app U).hom)
  letI : Algebra S B := φ.hom.toAlgebra
  let eK : ModuleCat.of B (RingHom.ker (m.app V).hom) ≅
      (ModuleCat.extendScalars φ.hom).obj N :=
    (originalHorizontalVerticalMeeting_affineKernelTensorEquiv C E v U hU).toModuleIso
  have hsquare : hV.fromSpec ≫ j = Spec.map φ ≫ hU.fromSpec := by
    simpa only [φ, V, j, Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec j hU hV le_rfl).symm
  exact idealAffineTildeIso m V hV ≪≫
    (tilde.functor B).mapIso eK ≪≫
    (affineTildePullbackIso φ).symm.app N ≪≫
    (Scheme.Modules.pullback (Spec.map φ)).mapIso
      ((idealAffineTildeIso E.ι U hU).symm ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app I) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map φ) hU.fromSpec).app I ≪≫
    (Scheme.Modules.pullbackCongr hsquare.symm).app I ≪≫
    (Scheme.Modules.pullbackComp hV.fromSpec j).symm.app I ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).symm.app G

/-- The ideal of the actual horizontal meeting in the full fibre has genuine
local rank-one frames, derived from the original effective relative Cartier divisor. -/
theorem originalHorizontalVerticalMeeting_ideal_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    LocallyRankOne (immersionIdealSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)) := by
  let j := C.f.fiberι v
  let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
  let I := immersionIdealSheaf E.ι
  let M := immersionIdealSheaf m
  let G := (Scheme.Modules.pullback j).obj I
  intro x
  obtain ⟨O, hxO, ⟨eO⟩⟩ := E.cartier (j x)
  obtain ⟨U, hU, hxU, hUO⟩ := exists_isAffineOpen_mem_and_subset hxO
  have eU : I.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app I ≪≫
      (Scheme.Modules.pullbackCongr (C.X.homOfLE_ι hUO).symm).app I ≪≫
      (Scheme.Modules.pullbackComp (C.X.homOfLE hUO) O.ι).symm.app I ≪≫
      (Scheme.Modules.pullback (C.X.homOfLE hUO)).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback O.ι).app I).symm ≪≫ eO) ≪≫
      pullbackUnitIso (C.X.homOfLE hUO)
  let j₀ := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  letI : IsAffineHom j₀ := inferInstance
  letI : IsAffineHom j := by
    change IsAffineHom (pullback.fst C.f j₀)
    exact MorphismProperty.pullback_fst C.f j₀ (inferInstance : IsAffineHom j₀)
  let V := j ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage j
  let e : M.restrict hV.fromSpec ≅ G.restrict hV.fromSpec :=
    meetingIdealAffinePullbackIso C E v U hU hV
  have hr : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
    simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  let eV : M.restrict V.ι ≅ G.restrict V.ι :=
    ((Scheme.Modules.restrictFunctorCongr hr).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app M ≪≫
      (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso e ≪≫
      ((Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app G).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hr).app G
  exact ⟨V, hxU, ⟨eV ≪≫ pullbackLocalFrame j I U eU⟩⟩

end ArithCoh.Faltings.Calculus
