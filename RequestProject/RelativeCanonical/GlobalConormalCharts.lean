module
public import RequestProject.RelativeCanonical.AffineIdealModel
public import RequestProject.RelativeCanonical.AffineSourceConormal
public import RequestProject.RelativeCanonical.ChartAdjunction

/-! Actual comparison of the global conormal sheaf with the equation-normalized
finite-free chart sheaves. All maps come from pullback, restriction and the actual
embedding kernel; quasicoherence is an explicit helper premise. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent]

/-- The actual global conormal on the source affine Spec is the transported I/I² sheaf. -/
def conormalAffineSpecIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
        (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)) := by
  let I := immersionIdealSheaf i
  let g := (hU.preimage i).fromSpec
  have hsquare : g ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  exact (Scheme.Modules.restrictFunctorIsoPullback g).app (immersionConormalSheaf i) ≪≫
    (Scheme.Modules.pullbackComp g i).app I ≪≫
    (Scheme.Modules.pullbackCongr hsquare).app I ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (i.app U)) hU.fromSpec).symm.app I ≪≫
    (Scheme.Modules.pullback (Spec.map (i.app U))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app I ≪≫
        idealAffineTildeIso i U hU) ≪≫
    affineSourceConormalIso (i.app U) (i.app_surjective U hU)

namespace RegularImmersionAtlas
variable {i} {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The actual global conormal restricts to the constructed actual chart conormal. -/
def globalConormalChartIso (j : A.ι) :
    (immersionConormalSheaf i).restrict (i ⁻¹ᵁ A.U j).ι ≅ A.conormalSheaf j := by
  let V := i ⁻¹ᵁ A.U j
  let hV := (A.affine j).preimage i
  let F := immersionConormalSheaf i
  let G := (Scheme.Modules.pullback
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
    (A.quotientConormalSheaf j)
  have e : F.restrict hV.fromSpec ≅ G := conormalAffineSpecIso i (A.U j) (A.affine j)
  exact ((Scheme.Modules.restrictFunctorCongr
      (show hV.isoSpec.hom ≫ hV.fromSpec = V.ι by
        simp only [V, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
    (Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app F ≪≫
    (Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.isoSpec.hom).app G ≪≫
    (Scheme.Modules.pullbackComp hV.isoSpec.hom
      (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
      (A.quotientConormalSheaf j)

/-- The global conormal has actual local frames of the required codimension. -/
def globalConormalFrame (j : A.ι) :
    (immersionConormalSheaf i).restrict (i ⁻¹ᵁ A.U j).ι ≅
      SheafOfModules.free (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) (Fin c) :=
  A.globalConormalChartIso j ≪≫ A.conormalSheafFreeIso j

end RegularImmersionAtlas
end ArithCoh.RelativeCanonical
