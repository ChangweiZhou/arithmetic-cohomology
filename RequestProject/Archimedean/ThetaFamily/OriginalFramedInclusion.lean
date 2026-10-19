import RequestProject.Archimedean.ThetaFamily.OriginalFramedPullback

/-! Actual divisor inclusions retain their original scalar under pullback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}

def originalPulledInclusion (j : M ⟶ SheafOfModules.unit X.ringCatSheaf) :
    (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.pullback f).map j ≫ (pullbackUnitIso f).hom

theorem originalPulledInclusion_unit (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (s : Γ(M, U)) :
    (originalPulledInclusion f j).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) =
      f.app U (j.app U s) := by
  have h := congrArg
    (fun q : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf)) =>
        q.app U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality j)
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
    (SheafOfModules.unit X.ringCatSheaf)).app U (j.app U s)) =
    ((Scheme.Modules.pullback f).map j).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s) at h
  exact (congrArg ((pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)) h.symm).trans
    (originalPullbackUnit_scalar f U (j.app U s))

/-- The constructed frame is the literal unit image of the original frame. -/
theorem originalFramedPullbackSection_eq_unit
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    originalFramedPullbackSection f e =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤
        (e.inv.app ⊤ (1 : Γ(X, ⊤))) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((originalFramedPullbackIso f e).hom.app ⊤)).injective
  have he : e.hom.app ⊤ (e.inv.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤)) :=
    congrArg (fun q => q.app ⊤ (1 : Γ(X, ⊤))) e.inv_hom_id
  have hf : (originalFramedPullbackIso f e).hom.app ⊤
      (originalFramedPullbackSection f e) = (1 : Γ(Y, ⊤)) :=
    congrArg (fun q => q.app ⊤ (1 : Γ(Y, ⊤)))
      (originalFramedPullbackIso f e).inv_hom_id
  have hu := originalFramedPullbackIso_unit f e ⊤ (e.inv.app ⊤ (1 : Γ(X, ⊤)))
  have hu1 := hu.trans ((congrArg (fun x : Γ(X, ⊤) => f.app ⊤ x) he).trans
    ((f.app ⊤).hom.map_one))
  exact hf.trans hu1.symm

/-- No scalar is lost by the actual pullback frame construction. -/
theorem originalPulledInclusion_frame
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf) :
    (originalPulledInclusion f j).app ⊤ (originalFramedPullbackSection f e) =
      f.app ⊤ (j.app ⊤ (e.inv.app ⊤ (1 : Γ(X, ⊤)))) := by
  rw [originalFramedPullbackSection_eq_unit]
  exact originalPulledInclusion_unit f j ⊤ (e.inv.app ⊤ (1 : Γ(X, ⊤)))

end ArithCoh.Archimedean.ThetaFamily
