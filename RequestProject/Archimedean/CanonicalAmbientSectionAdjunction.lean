import RequestProject.Archimedean.ComplexFibreAmbientCanonicalNormalization

/-! Canonical section adjoints for the original ambient top differentials.
All maps below use the original sheafification and pullback units. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction

variable {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (.of R))

/-- The original top-differential sheafification map, bundled linearly. -/
def topToSectionsLinear (d : ℕ) (U : X.Opens) :
    letI := p.sectionsAlgebra U
    ModuleCat.of Γ(X, U) (⋀[Γ(X, U)]^d (p.kaehlerPresheaf.obj (op U))) ⟶
      ModuleCat.of Γ(X, U) Γ(p.topDifferentials d, U) :=
  ModuleCat.ofHom
    ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
        ((Scheme.Modules.presheafExteriorPower X d).obj p.kaehler.val)).app (op U)).hom.comp
      (exteriorPower.map d (p.kaehlerToSectionsₗ U)))

@[simp] theorem topToSectionsLinear_apply (d : ℕ) (U : X.Opens)
    (x : ⋀[Γ(X, U)]^d (p.kaehlerPresheaf.obj (op U))) :
    topToSectionsLinear p d U x = p.topToSections d U x := rfl

variable {A : CommRingCat} {Y : Scheme} (f : Spec A ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (hU : ⊤ ≤ f ⁻¹ᵁ U)

/-- Actual adjunction-unit pullback followed by restriction to the full affine source. -/
def canonicalPullbackSection (s : Γ(M, U)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s)

theorem canonicalPullbackSection_add (s t : Γ(M, U)) :
    canonicalPullbackSection f M U hU (s + t) =
      canonicalPullbackSection f M U hU s + canonicalPullbackSection f M U hU t := by
  simp only [canonicalPullbackSection, map_add]

theorem canonicalPullbackSection_smul (r : Γ(Y, U)) (s : Γ(M, U)) :
    canonicalPullbackSection f M U hU (r • s) =
      f.appLE U ⊤ hU r • canonicalPullbackSection f M U hU s := by
  unfold canonicalPullbackSection
  rw [Scheme.Modules.Hom.app_smul]
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hU).op
      (f.app U r • (show Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) from
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s))) = _
  rw [Scheme.Modules.map_smul]
  rfl

/-- The scalar map is read from the actual geometric morphism. -/
def canonicalSectionScalarMap : Γ(Y, U) ⟶ A :=
  f.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso A).hom

/-- The actual pulled-back sections form a linear map with the literal
geometric scalar map, before extending scalars. -/
def canonicalPullbackSectionLinear :
    ModuleCat.of Γ(Y, U) Γ(M, U) ⟶
      (ModuleCat.restrictScalars (canonicalSectionScalarMap f U hU).hom).obj
        ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback f).obj M)) :=
  ModuleCat.ofHom
    (X := ModuleCat.of Γ(Y, U) Γ(M, U))
    (Y := (ModuleCat.restrictScalars (canonicalSectionScalarMap f U hU).hom).obj
      ((moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pullback f).obj M))) {
    toFun := canonicalPullbackSection f M U hU
    map_add' := canonicalPullbackSection_add f M U hU
    map_smul' := by
      intro r s
      change canonicalPullbackSection f M U hU (r • s) =
        (canonicalSectionScalarMap f U hU r) • canonicalPullbackSection f M U hU s
      rw [canonicalPullbackSection_smul, Scheme.Modules.smul_Spec_def]
      simp only [canonicalSectionScalarMap, ConcreteCategory.comp_apply,
        Iso.hom_inv_id_apply]
      change _ = (Spec A).presheaf.map (𝟙 _) (f.appLE U ⊤ hU r) • _
      rw [(Spec A).presheaf.map_id]
      rfl }

variable {B : CommRingCat} (H : ModuleCat B) (N : (Spec A).Modules)
    (χ : B ⟶ A)
    (q : H ⟶ (ModuleCat.restrictScalars χ.hom).obj
      ((moduleSpecΓFunctor (R := A)).obj N))

/-- Extend actual original sections, then apply the genuine tilde adjunction. -/
def canonicalSectionAdjoint : tilde ((ModuleCat.extendScalars χ.hom).obj H) ⟶ N :=
  ((tilde.adjunction (R := A)).homEquiv _ N).symm
    (((ModuleCat.extendRestrictScalarsAdj χ.hom).homEquiv H _).symm q)

/-- Pointwise form of the tilde adjunction, with no morphism unfolded. -/
theorem tildeHomEquiv_apply {P : ModuleCat A} (v : tilde P ⟶ N) (x : P) :
    (tilde.adjunction.homEquiv P N v) x = v.app ⊤ (tilde.toOpen P ⊤ x) := rfl

/-- The two actual adjunctions retain the original section on `1 ⊗ x`. -/
theorem canonicalSectionAdjoint_one_tmul (x : H) :
    (canonicalSectionAdjoint H N χ q).app ⊤
      (tilde.toOpen ((ModuleCat.extendScalars χ.hom).obj H) ⊤
        ((1 : A) ⊗ₜ[B,χ.hom] x)) = q x := by
  let v := ((ModuleCat.extendRestrictScalarsAdj χ.hom).homEquiv H _).symm q
  have ht := congrArg (fun k => k ((1 : A) ⊗ₜ[B,χ.hom] x))
    (((tilde.adjunction (R := A)).homEquiv _ N).apply_symm_apply v)
  dsimp only at ht
  rw [tildeHomEquiv_apply] at ht
  refine ht.trans ?_
  have he := congrArg (fun k : H ⟶ (ModuleCat.restrictScalars χ.hom).obj
      ((moduleSpecΓFunctor (R := A)).obj N) => k x)
    (((ModuleCat.extendRestrictScalarsAdj χ.hom).homEquiv H _).apply_symm_apply q)
  exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply v x).symm.trans he

end ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
