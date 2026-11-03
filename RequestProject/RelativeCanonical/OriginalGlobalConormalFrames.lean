module

public import RequestProject.Archimedean.ActualAffineConormalSheaf
public import RequestProject.RelativeCanonical.AffineSourceConormal
public import RequestProject.RelativeCanonical.ConormalChartFrameCore
public import RequestProject.ClosedImmersion.ClosedImmersionPushforwardQuasicoherentCore

@[expose] public section

/-! Actual global conormal frames from the original embedding ideal and regular
atlas. This consumer reuses the accepted native affine conormal comparison;
ideal quasicoherence is derived rather than supplied. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.RelativeCanonical
namespace ArithCoh.Mumford.OriginalConormal

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]

/-- Native global conormal on the affine source, with ideal coherence discharged. -/
def conormalAffineSpecIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec ≅
      (Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
        (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)) := by
  haveI := immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion i
  exact ArithCoh.Archimedean.originalConormalAffineTensorIso i U hU ≪≫
    ((affineTildePullbackIso (i.app U)).app
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).symm ≪≫
    affineSourceConormalIso (i.app U) (i.app_surjective U hU)

variable {i} {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The literal global conormal restricts to the same equation-normalized chart sheaf. -/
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

/-- The actual global conormal has the regular equations as local free frames. -/
def globalConormalFrame (j : A.ι) :
    (immersionConormalSheaf i).restrict (i ⁻¹ᵁ A.U j).ι ≅
      SheafOfModules.free (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) (Fin c) :=
  globalConormalChartIso A j ≪≫ A.conormalSheafFreeIso j

variable {K : Type} [Field K] [NumberField K]

/-- Specialization to the original arithmetic curve and its given geometric atlas. -/
def arithmeticConormalFrame (C : LCIProjectiveFlatRelativeCurve K)
    (j : C.regularImmersion.ι) :
    (immersionConormalSheaf C.embedding).restrict
        (C.embedding ⁻¹ᵁ C.regularImmersion.U j).ι ≅
      SheafOfModules.free
        (R := (C.embedding ⁻¹ᵁ C.regularImmersion.U j).toScheme.ringCatSheaf)
        (Fin C.codimension) := by
  letI := C.closed
  exact globalConormalFrame C.regularImmersion j

/-- Local freeness of the original arithmetic conormal, with its rank derived. -/
theorem arithmeticConormal_locallyFree (C : LCIProjectiveFlatRelativeCurve K) :
    ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧
      Nonempty ((immersionConormalSheaf C.embedding).restrict U.ι ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin C.codimension)) := by
  intro x
  have hx : x ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨arithmeticConormalFrame C j⟩⟩

end ArithCoh.Mumford.OriginalConormal
