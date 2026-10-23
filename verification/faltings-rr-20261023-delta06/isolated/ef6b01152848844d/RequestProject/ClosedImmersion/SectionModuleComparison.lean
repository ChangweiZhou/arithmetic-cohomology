module

public import RequestProject.ClosedImmersion.ChartModules

/-! Linear comparison of the canonical affine chart modules with actual sections.
The coefficient action is the one induced by the structure-sheaf maps. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ArithCoh.ClosedImmersion
variable {X : Scheme.{u}} (L : X.Modules) (V : X.Opens) (hV : IsAffineOpen V)

/-- The canonical affine Spec representative has the original coordinate-ring-linear sections. -/
def affineOpenSectionsLinearIso :
    (moduleSpecΓFunctor (R := Γ(X, V))).obj
      ((L.restrict V.ι).restrict hV.isoSpec.inv) ≅
      ModuleCat.of Γ(X, V) Γ(L, V) := by
  let f := hV.isoSpec.inv
  let N := L.restrict V.ι
  have ht : (⊤ : V.toScheme.Opens) = f ''ᵁ ⊤ := by
    simp [f]
  let β : Γ(N.restrict f, ⊤) ≅ Γ(N, ⊤) :=
    N.restrictAppIso f ⊤ ≪≫ N.presheaf.mapIso (eqToIso ht).op
  let γ : Γ(N, ⊤) ≅ Γ(L, V) :=
    L.restrictAppIso V.ι ⊤ ≪≫ L.presheaf.mapIso (eqToIso V.ι_image_top.symm).op
  have hring :
      (Scheme.ΓSpecIso Γ(X, V)).inv ≫ (f.appIso ⊤).inv ≫
        V.toScheme.presheaf.map (eqToHom ht).op = V.topIso.inv := by
    apply (cancel_epi V.topIso.hom).mp
    rw [Iso.hom_inv_id]
    calc
      V.topIso.hom ≫ ((Scheme.ΓSpecIso Γ(X, V)).inv ≫ (f.appIso ⊤).inv ≫
          V.toScheme.presheaf.map (eqToHom ht).op) =
          f.appTop ≫ (f.appIso ⊤).inv ≫ V.toScheme.presheaf.map (eqToHom ht).op := by
        rw [show f.appTop = V.topIso.hom ≫ (Scheme.ΓSpecIso Γ(X, V)).inv from
          hV.isoSpec_inv_appTop]
        simp only [Category.assoc]
      _ = 𝟙 _ := by
        have happ := f.app_appIso_inv (⊤ : V.toScheme.Opens)
        change f.appTop ≫ (f.appIso ⊤).inv = _ at happ
        rw [← Category.assoc, happ, ← V.toScheme.presheaf.map_comp]
        convert V.toScheme.presheaf.map_id (op ⊤) using 1
  have hβ (c : Γ(Spec Γ(X, V), ⊤)) (s : Γ(N.restrict f, ⊤)) :
      β.hom (c • s) =
        V.toScheme.presheaf.map (eqToHom ht).op ((f.appIso ⊤).inv c) • β.hom s := by
    change N.presheaf.map (eqToHom ht).op ((N.restrictAppIso f ⊤).hom (c • s)) = _
    rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
    exact N.map_smul (eqToHom ht) _ _
  have hγ (c : Γ(V.toScheme, ⊤)) (s : Γ(N, ⊤)) :
      γ.hom (c • s) = V.topIso.hom c • γ.hom s := by
    change L.presheaf.map (eqToHom V.ι_image_top.symm).op
      ((L.restrictAppIso V.ι ⊤).hom (c • s)) = _
    rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
    simpa only [Scheme.Opens.ι_appIso, Iso.refl_inv, CommRingCat.id_apply] using
      L.map_smul (eqToHom V.ι_image_top.symm) c (show Γ(L, V.ι ''ᵁ ⊤) from s)
  letI : Module Γ(X, V) Γ(N.restrict f, ⊤) :=
    ((moduleSpecΓFunctor (R := Γ(X, V))).obj (N.restrict f)).isModule
  refine ModuleCat.isoMk (β ≪≫ γ) ?_
  intro r
  ext s
  change Γ(N.restrict f, ⊤) at s
  symm
  change γ.hom (β.hom (r • s : Γ(N.restrict f, ⊤))) =
    (r • γ.hom (β.hom s) : Γ(L, V))
  rw [Scheme.Modules.smul_Spec_def]
  rw [show (⊤ : (Spec Γ(X, V)).Opens).leTop.op = 𝟙 (op ⊤) from Subsingleton.elim _ _,
    (Spec Γ(X, V)).presheaf.map_id (op ⊤)]
  simp only [CommRingCat.id_apply]
  rw [hβ, hγ]
  have hr := congrArg (fun k : Γ(X, V) ⟶ Γ(V.toScheme, ⊤) ↦ k r) hring
  change V.toScheme.presheaf.map (eqToHom ht).op
    ((f.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, V)).inv r)) = V.topIso.inv r at hr
  rw [hr, Iso.inv_hom_id_apply]

variable {Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

/-- Raw inverse-image sections with the actual target-coordinate-ring action. -/
def rawChartSectionModule : ModuleCat.{u} Γ(Y, U) :=
  (ModuleCat.restrictScalars (i.app U).hom).obj
    (ModuleCat.of Γ(X, i ⁻¹ᵁ U) Γ(L, i ⁻¹ᵁ U))

/-- The constructed chart module is linearly isomorphic to the raw inverse-image sections. -/
def affineChartModuleSectionsIso :
    affineChartModule i L U hU ≅ rawChartSectionModule L i U :=
  (ModuleCat.restrictScalars (i.app U).hom).mapIso
    (affineOpenSectionsLinearIso L (i ⁻¹ᵁ U) (hU.preimage i))

omit [IsClosedImmersion i] in
/-- The raw section action is literally restriction of scalars along `i.app U`. -/
lemma rawChartSectionModule_smul (r : Γ(Y, U)) (s : rawChartSectionModule L i U) :
    r • s = (i.app U r) • (show Γ(L, i ⁻¹ᵁ U) from s) := rfl

variable [X.IsSeparated] {𝔘 : ArithCoh.Curves.FiniteAffineCover X}

include hU in
/-- Finiteness of raw sections follows from the proved finite chart model. -/
theorem rawChartSectionModule_finite (A : ArithCoh.Curves.LineBundleAtlas L 𝔘) :
    Module.Finite Γ(Y, U) (rawChartSectionModule L i U) := by
  haveI := affineChartModule_finite i L U hU A
  exact Module.Finite.equiv (affineChartModuleSectionsIso L i U hU).toLinearEquiv

include hU in
/-- Raw inverse-image sections are finitely presented over a Noetherian coordinate ring. -/
theorem rawChartSectionModule_finitePresentation [IsNoetherianRing Γ(Y, U)]
    (A : ArithCoh.Curves.LineBundleAtlas L 𝔘) :
    Module.FinitePresentation Γ(Y, U) (rawChartSectionModule L i U) := by
  haveI := rawChartSectionModule_finite L i U hU A
  exact Module.finitePresentation_of_finite Γ(Y, U) _

end ArithCoh.ClosedImmersion
