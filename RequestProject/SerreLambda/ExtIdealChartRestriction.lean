module

public import RequestProject.SerreLambda.ExtIdealBaseChange
public import RequestProject.SerreLambda.ExtIdealAffineUnit
public import RequestProject.SerreLambda.ExtAffineSectionRestriction

/-! The existing affine ideal tilde comparison commutes with the actual
restriction map between two affine charts. Both sides are fixed by their
actual adjunction units; no chart compatibility is an input assumption. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u

/-- The actual geometric unit detects maps out of the affine pullback model. -/
theorem affineTildeGeometricUnit_hom_ext {B A : CommRingCat.{u}} (φ : B ⟶ A)
    (M : ModuleCat.{u} B) {N : (Spec A).Modules}
    {f g : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶ N}
    (h : affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map f =
      affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map g) : f = g := by
  let adj := (((tilde.adjunction (R := B)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
      (affinePushforwardSectionsNatIso φ))
  apply (adj.homEquiv M N).injective
  change adj.unit.app M ≫ _ = adj.unit.app M ≫ _
  rw [← affineTildeGeometricUnit_eq]
  exact h

variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]
  {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)

omit [(immersionIdealSheaf i).IsQuasicoherent] in
/-- The actual affine ideal-section coordinates take the geometric pullback
unit to the genuine restriction on the actual embedding kernel. -/
theorem idealAffinePullbackUnit_sections :
    (moduleSpecΓFunctor (R := Γ(Y, U))).map
      ((Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app
            ((immersionIdealSheaf i).restrict hU.fromSpec) ≫
        (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).map
          (affineSpecPullbackRestrictionIso (immersionIdealSheaf i) hU hV h).hom) ≫
      (affinePushforwardSectionsNatIso (Y.presheaf.map (homOfLE h).op)).hom.app
        ((immersionIdealSheaf i).restrict hV.fromSpec) ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (idealAffineSectionsIso i V hV).hom =
      (idealAffineSectionsIso i U hU).hom ≫ idealKernelRestrictionHom i h := by
  let M := immersionIdealSheaf i
  let R := ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom
  have hM : actualSectionRestriction M h ≫ R.map (idealSectionsIso i V).hom =
      (idealSectionsIso i U).hom ≫ idealKernelRestrictionHom i h := by
    rw [← idealSectionsIso_restriction_hom i h]
    simp only [Iso.hom_inv_id_assoc]
    rfl
  have hs := affineSpecPullbackUnit_sections M hU hV h
  have ht := congrArg (fun k => k ≫ R.map (idealSectionsIso i V).hom) hs
  simpa only [idealAffineSectionsIso, affineSpecSectionsIso, Iso.trans_hom,
    Functor.map_comp, Category.assoc, hM] using ht

/-- The actual two-chart square for the existing affine ideal tilde models. -/
theorem idealAffineTildeIso_restriction :
    (Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).map
        (idealAffineTildeIso i U hU).hom ≫ idealTildeBaseChangeMap i h =
      (affineSpecPullbackRestrictionIso (immersionIdealSheaf i) hU hV h).hom ≫
        (idealAffineTildeIso i V hV).hom := by
  let φ := Y.presheaf.map (homOfLE h).op
  let M := immersionIdealSheaf i
  let HU := M.restrict hU.fromSpec
  let HV := M.restrict hV.fromSpec
  let IU := ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)
  let IV := ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom)
  let F := Scheme.Modules.pullback (Spec.map φ)
  let G := Scheme.Modules.pushforward (Spec.map φ)
  let ΓB := moduleSpecΓFunctor (R := Γ(Y, U))
  let ΓS := moduleSpecΓFunctor (R := Γ(Y, V))
  let R := ModuleCat.restrictScalars φ.hom
  let E := affinePushforwardSectionsNatIso φ
  let eU := idealAffineTildeIso i U hU
  let eV := idealAffineTildeIso i V hV
  let sU := idealAffineSectionsIso i U hU
  let sV := idealAffineSectionsIso i V hV
  let eH := affineSpecPullbackRestrictionIso M hU hV h
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  have hVunit : ΓS.map eV.inv ≫ sV.hom = (tilde.isoTop IV).inv := by
    apply (cancel_epi (tilde.isoTop IV).hom).mp
    calc
      (tilde.isoTop IV).hom ≫ (ΓS.map eV.inv ≫ sV.hom) = 𝟙 _ :=
        idealAffineTildeIso_unit_coordinates i V hV
      _ = (tilde.isoTop IV).hom ≫ (tilde.isoTop IV).inv := (Iso.hom_inv_id _).symm
  have hA : affineTildeGeometricUnit φ IU ≫
      (ΓS ⋙ R).map (idealTildeBaseChangeMap i h ≫ eV.inv) ≫ R.map sV.hom =
      idealKernelRestrictionHom i h := by
    rw [Functor.map_comp, Category.assoc]
    change affineTildeGeometricUnit φ IU ≫ (ΓS ⋙ R).map (idealTildeBaseChangeMap i h) ≫
      (R.map (ΓS.map eV.inv) ≫ R.map sV.hom) = _
    rw [← Functor.map_comp, hVunit]
    exact idealTildeBaseChangeMap_unit i h
  let ψ := F.map eU.inv ≫ eH.hom
  have he : ΓB.map (G.map ψ) ≫ E.hom.app HV =
      E.hom.app (F.obj (tilde IU)) ≫ (ΓS ⋙ R).map ψ := E.hom.naturality ψ
  have hu : adj.unit.app (tilde IU) ≫ G.map ψ =
      eU.inv ≫ adj.unit.app HU ≫ G.map eH.hom := by
    have hn := adj.unit.naturality eU.inv
    change eU.inv ≫ adj.unit.app HU = adj.unit.app (tilde IU) ≫ G.map (F.map eU.inv) at hn
    dsimp only [ψ]
    rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  have hB : affineTildeGeometricUnit φ IU ≫ (ΓS ⋙ R).map ψ ≫ R.map sV.hom =
      idealKernelRestrictionHom i h := by
    calc
      affineTildeGeometricUnit φ IU ≫ (ΓS ⋙ R).map ψ ≫ R.map sV.hom =
          (tilde.adjunction (R := Γ(Y, U))).unit.app IU ≫
            ΓB.map (adj.unit.app (tilde IU)) ≫
              (E.hom.app (F.obj (tilde IU)) ≫ (ΓS ⋙ R).map ψ) ≫ R.map sV.hom := by
        simp only [affineTildeGeometricUnit, ΓB, adj, E, F, Category.assoc]
      _ = (tilde.adjunction (R := Γ(Y, U))).unit.app IU ≫
          ΓB.map (adj.unit.app (tilde IU) ≫ G.map ψ) ≫ E.hom.app HV ≫ R.map sV.hom := by
        rw [← he]
        simp only [Functor.map_comp, Category.assoc]
      _ = (tilde.adjunction (R := Γ(Y, U))).unit.app IU ≫
          ΓB.map eU.inv ≫ ΓB.map (adj.unit.app HU ≫ G.map eH.hom) ≫
            E.hom.app HV ≫ R.map sV.hom := by
        rw [hu, Functor.map_comp]
        simp only [Category.assoc]
      _ = sU.inv ≫ (ΓB.map (adj.unit.app HU ≫ G.map eH.hom) ≫
          E.hom.app HV ≫ R.map sV.hom) := by
        rw [← Category.assoc, idealAffineTildeIso_unit]
      _ = sU.inv ≫ (sU.hom ≫ idealKernelRestrictionHom i h) := by
        rw [idealAffinePullbackUnit_sections i hU hV h]
      _ = idealKernelRestrictionHom i h := by simp
  have hc : idealTildeBaseChangeMap i h ≫ eV.inv = ψ := by
    apply affineTildeGeometricUnit_hom_ext φ IU
    apply (cancel_mono (R.map sV.hom)).mp
    exact hA.trans hB.symm
  have hd := congrArg (fun k => F.map eU.hom ≫ k ≫ eV.hom) hc
  simpa only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp] using hd

end ArithCoh.SerreLambda
