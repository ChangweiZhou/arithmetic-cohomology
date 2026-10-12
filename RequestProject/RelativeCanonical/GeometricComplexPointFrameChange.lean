module
public import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-!
# Actual geometric point-fibre frame changes

Uncompiled reconstruction for the Faltings Theorem 1(iii) path. The maps
below are those induced by the original sheaf pullback, rather than maps
between independently selected scalar lines. Identifying the displayed
scalar with evaluation of a Cartier transition remains a later lemma.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)

/-- On a fixed open, the original point-frame change is the pullback of
precisely the original local sheaf-frame change. All factorization and
restriction comparisons cancel canonically. -/
theorem pointPullbackFrameIso_change (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (e₁ e₂ : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (pointPullbackFrameIso F p U pU hp e₂).inv ≫
        (pointPullbackFrameIso F p U pU hp e₁).hom =
      (pullbackUnitIso pU).inv ≫
        (Scheme.Modules.pullback pU).map (e₂.inv ≫ e₁.hom) ≫
        (pullbackUnitIso pU).hom := by
  have hcancel :
      (Scheme.Modules.pullback pU).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F) ≫
        (Scheme.Modules.pullback pU).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F) = 𝟙 _ :=
    Iso.map_hom_inv_id ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F)
      (Scheme.Modules.pullback pU)
  simp [pointPullbackFrameIso, Functor.map_comp, Category.assoc, reassoc_of% hcancel]

variable {U V : X.Opens}
  (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
  (eU : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
  (pV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (hpV : pV ≫ V.ι = p)
  (eV : F.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

/-- The scalar is computed from the actual original fibre coordinates. -/
def geometricComplexPointFrameTransition : ℂ :=
  geometricComplexPointFibreCoordinates F p U pU hpU eU
    ((geometricComplexPointFibreCoordinates F p V pV hpV eV).symm 1)

/-- The actual fibre coordinate changes by its computed scalar. -/
theorem geometricComplexPointFrameTransition_apply
    (v : GeometricComplexPointFibre F p) :
    geometricComplexPointFibreCoordinates F p U pU hpU eU v =
      geometricComplexPointFrameTransition F p pU hpU eU pV hpV eV *
        geometricComplexPointFibreCoordinates F p V pV hpV eV v := by
  let cU := geometricComplexPointFibreCoordinates F p U pU hpU eU
  let cV := geometricComplexPointFibreCoordinates F p V pV hpV eV
  have hv : v = cV v • cV.symm 1 := by
    apply cV.injective
    simp
  change cU v = cU (cV.symm 1) * cV v
  calc
    cU v = cU (cV v • cV.symm 1) := congrArg cU hv
    _ = cV v * cU (cV.symm 1) := by rw [map_smul]; rfl
    _ = cU (cV.symm 1) * cV v := mul_comm _ _

/-- The actual frame-change scalar cannot vanish. -/
theorem geometricComplexPointFrameTransition_ne_zero :
    geometricComplexPointFrameTransition F p pU hpU eU pV hpV eV ≠ 0 := by
  intro h
  have hz : (geometricComplexPointFibreCoordinates F p V pV hpV eV).symm 1 = 0 := by
    apply (geometricComplexPointFibreCoordinates F p U pU hpU eU).injective
    simpa only [map_zero] using h
  have hone := congrArg (geometricComplexPointFibreCoordinates F p V pV hpV eV) hz
  exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using hone)

end ArithCoh.RelativeCanonical
