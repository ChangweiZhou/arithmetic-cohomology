import RequestProject.RelativeCanonical.LocalFramePullbackSection

/-! The literal pullback of a globally framed original divisor factor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}

/-- The actual pullback of the supplied original unit comparison. -/
def originalFramedPullbackIso (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    (Scheme.Modules.pullback f).obj M ≅ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.pullback f).mapIso e ≪≫ pullbackUnitIso f

theorem originalPullbackUnit_scalar (U : X.Opens) (s : Γ(X, U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).app U s) = f.app U s := by
  have h : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (pullbackUnitIso f).hom = _
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  exact congrArg (fun q => q.app U s) h

/-- The original adjunction-unit section has exactly the pulled scalar coordinate. -/
theorem originalFramedPullbackIso_unit (e : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (s : Γ(M, U)) :
    (originalFramedPullbackIso f e).hom.app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) =
      f.app U (e.hom.app U s) := by
  have h := congrArg
    (fun q : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf)) =>
        q.app U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality e.hom)
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
    (((Scheme.Modules.pullback f).map e.hom).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s)) = _
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
    (SheafOfModules.unit X.ringCatSheaf)).app U (e.hom.app U s)) =
    ((Scheme.Modules.pullback f).map e.hom).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) at h
  exact (congrArg ((pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)) h.symm).trans
    (originalPullbackUnit_scalar f U (e.hom.app U s))

/-- The actual pulled frame, normalized by the original unit isomorphism. -/
def originalFramedPullbackSection (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  (originalFramedPullbackIso f e).inv.app ⊤ (1 : Γ(Y, ⊤))

theorem originalFramedPullbackSection_isFrame
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    Scheme.Modules.IsFrameOn (originalFramedPullbackSection f e) ⊤ :=
  (Scheme.Modules.isFrameOn_unitSection (U := (⊤ : Y.Opens)) ⊤).map_iso
    (originalFramedPullbackIso f e).symm

end ArithCoh.Archimedean.ThetaFamily
