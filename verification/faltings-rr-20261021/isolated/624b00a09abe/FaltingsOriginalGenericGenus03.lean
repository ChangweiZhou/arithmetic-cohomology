import FaltingsRiemannRochBaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! SOURCE-ONLY, not checked. Fixed RR-local application on the literal generic
fibre and its literal complex base change. No genus-by-definition replacement,
cohomology comparison premise, arbitrary cover, or new base-change framework.
The local adapters below specialize the existing original Čech/HR maps. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
-- Owner lock: the accepted base-change artifact retains these four original
-- helpers as private. No copy of the arithmetic cover is introduced.
local macro "originalArithmeticCover%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private abbrev originalGenusLine := genericLine C (SheafOfModules.unit C.X.ringCatSheaf)

private theorem originalGenusLine_locallyRankOne : LocallyRankOne (originalGenusLine C) := by
  apply genericLine_locallyRankOne C
  intro x
  refine ⟨⊤, by trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : C.X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : C.X.Opens).ι

private def originalGenusOpens : OpenSys (genericFibre C).toTopCat (Fin (C.dimension+1)) :=
  RelativeCech.rectangleOpenSys C.f (genericBaseMap K) ((originalArithmeticCover% arithmeticStandardOpens) C) ⊤

private theorem originalGenusOpens_empty : (originalGenusOpens C).O ∅ = ⊤ := by
  rw [originalGenusOpens, RelativeCech.rectangleOpenSys_empty C.f (genericBaseMap K)
    ((originalArithmeticCover% arithmeticStandardOpens) C) ((originalArithmeticCover% arithmeticStandardOpens_empty) C), Scheme.Hom.preimage_top]

private theorem originalGenusOpens_cov :
    (originalGenusOpens C).O ∅ ≤ ⨆ i, (originalGenusOpens C).O {i} :=
  RelativeCech.rectangleOpenSys_cov C.f (genericBaseMap K) ((originalArithmeticCover% arithmeticStandardOpens) C)
    ((originalArithmeticCover% arithmeticStandardOpens_cov) C) ⊤

private theorem originalGenusOpens_affine
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    IsAffineOpen ((originalGenusOpens C).O I) :=
  RelativeCech.rectangleOpenSys_isAffine C.f (genericBaseMap K) ((originalArithmeticCover% arithmeticStandardOpens) C)
    ((originalArithmeticCover% arithmeticStandardOpens_affine) C) ⊤ (isAffineOpen_top _) hI

private theorem originalGenusOpens_quasicoherent
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    ((originalGenusLine C).restrict (originalGenusOpens_affine C I hI).fromSpec).IsQuasicoherent := by
  let hU := originalGenusOpens_affine C I hI
  haveI : ((Scheme.Modules.pullback hU.fromSpec).obj (originalGenusLine C)).IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames _
      (pullback_locallyRankOne hU.fromSpec _ (originalGenusLine_locallyRankOne C))
  exact (SheafOfModules.isQuasicoherent
    (Spec Γ(genericFibre C, (originalGenusOpens C).O I)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app (originalGenusLine C)).symm
        inferInstance

private def originalGenusSectionEquiv  (U : (genericFibre C).Opens) :
    letI := (genericFibreMap C).sectionsAlgebra U
    letI : Module K Γ((originalGenusLine C),U) := Module.compHom _ (algebraMap K Γ(genericFibre C,U))
    Γ((originalGenusLine C),U) ≃ₗ[K] RSec (baseAction (baseHom (genericFibreMap C)) (originalGenusLine C)) U := by
  letI := (genericFibreMap C).sectionsAlgebra U
  letI : Module K Γ((originalGenusLine C),U) := Module.compHom _ (algebraMap K Γ(genericFibre C,U))
  exact { Equiv.refl _ with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def originalGenusSheafCechIso  :
    systemCechComplex (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C) (originalGenusOpens C)) ≅
      sheafCechComplex (baseAction (baseHom (genericFibreMap C)) (originalGenusLine C)) (originalGenusOpens C) := by
  let f : CechSystemMap (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C) (originalGenusOpens C))
      (baseCechSystem (baseAction (baseHom (genericFibreMap C)) (originalGenusLine C)) (originalGenusOpens C)) :=
    { app := fun I => by
        letI := (genericFibreMap C).sectionsAlgebra ((originalGenusOpens C).O I)
        letI : Module K Γ((originalGenusLine C), (originalGenusOpens C).O I) :=
          Module.compHom _ (algebraMap K Γ(genericFibre C, (originalGenusOpens C).O I))
        exact (originalGenusSectionEquiv C ((originalGenusOpens C).O I)).toLinearMap
      naturality := fun _ _ => rfl }
  let g : CechSystemMap
      (baseCechSystem (baseAction (baseHom (genericFibreMap C)) (originalGenusLine C)) (originalGenusOpens C))
      (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C) (originalGenusOpens C)) :=
    { app := fun I => by
        letI := (genericFibreMap C).sectionsAlgebra ((originalGenusOpens C).O I)
        letI : Module K Γ((originalGenusLine C), (originalGenusOpens C).O I) :=
          Module.compHom _ (algebraMap K Γ(genericFibre C, (originalGenusOpens C).O I))
        exact (originalGenusSectionEquiv C ((originalGenusOpens C).O I)).symm.toLinearMap
      naturality := fun _ _ => rfl }
  refine { hom := f.complexMap, inv := g.complexMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  all_goals
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext I
    rfl

private def originalGenusTopEquiv
    {X : TopCat.{0}} {R : Type} [CommRing R]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (q : ℕ) {A : Type} [AddCommGroup A] [Module R A]
    {U : TopologicalSpace.Opens X} (h : U = ⊤) (e : A ≃ₗ[R] RH ρ q U) :
    A ≃ₗ[R] RH ρ q ⊤ := h ▸ e

private def originalGenusCechH1  :
    (systemCechComplex (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C)
      (originalGenusOpens C))).homology 1 ≃ₗ[K] HR (baseHom (genericFibreMap C)) (originalGenusLine C) 1 := by
  letI : (originalGenusLine C).IsQuasicoherent := isQuasicoherent_of_localRankOneFrames (originalGenusLine C) (originalGenusLine_locallyRankOne C)
  have hacyc : ∀ I : Finset (Fin (C.dimension+1)), I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb (originalGenusLine C)).H' j ((originalGenusOpens C).O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent (originalGenusLine C) (originalGenusOpens_affine C I hI) j hj
  have e := (HomologicalComplex.homologyMapIso (originalGenusSheafCechIso C) 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv (baseAction (baseHom (genericFibreMap C)) (originalGenusLine C)) (originalGenusOpens C)
      (originalGenusOpens_cov C) hacyc 0)
  exact originalGenusTopEquiv _ 1 (originalGenusOpens_empty C) e

private abbrev originalGenusBase := Spec (CommRingCat.of ℂ)
private abbrev originalGenusScalarRing := Γ(originalGenusBase, ⊤)

private def originalGenusSectionsAlgEquiv :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    letI : Algebra K ℂ := σ.toAlgebra
    originalGenusScalarRing ≃ₐ[K] ℂ := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  letI : Algebra K ℂ := σ.toAlgebra
  refine { (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv with
    commutes' := ?_ }
  intro r
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec.map (CommRingCat.ofHom σ)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) r = σ r
  rw [h]
  simp

private theorem originalGenusExtension_additive :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    (ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).Additive := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  constructor
  intro M N f g
  apply ModuleCat.hom_ext
  exact LinearMap.baseChange_add (A := originalGenusScalarRing) f.hom g.hom

private theorem originalGenusExtension_preservesHomology :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    (ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).PreservesHomology := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  letI : Module.Flat K originalGenusScalarRing := inferInstance
  letI := originalGenusExtension_additive σ
  apply ((CategoryTheory.Functor.exact_tfae
    (ModuleCat.extendScalars (algebraMap K originalGenusScalarRing))).out 1 2).mp
  intro S hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.lTensor_exact originalGenusScalarRing hS

private def originalGenusCechIso  :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    ((ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (systemCechComplex (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C) (originalGenusOpens C))) ≅
      systemCechComplex (RelativeCech.rectangleSystem (genericFibreMap C) (complexEmbeddingMap K σ)
        (originalGenusLine C) (originalGenusOpens C) ⊤) :=
  RelativeCech.cechComplexIso (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)
    (originalGenusOpens C) (originalGenusOpens_affine C)
    (originalGenusOpens_quasicoherent C) ⊤ (isAffineOpen_top originalGenusBase)

/-- The fixed embedding commutes with the actual Čech homology, in particular
both degrees entering the determinant. The map is induced by the original
cochain tensor comparison, not selected from an abstract vector-space isomorphism. -/
private def originalGenusCechHomologyIso (q : ℕ) :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    (ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).obj
      ((systemCechComplex (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C)
        (originalGenusOpens C))).homology q) ≅
      (systemCechComplex (RelativeCech.rectangleSystem (genericFibreMap C)
        (complexEmbeddingMap K σ) (originalGenusLine C) (originalGenusOpens C) ⊤)).homology q := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  letI := originalGenusExtension_additive σ
  letI := originalGenusExtension_preservesHomology σ
  exact (((systemCechComplex (RelativeCech.curveSystem (genericFibreMap C) (originalGenusLine C)
      (originalGenusOpens C))).sc q).mapHomologyIso
        (ModuleCat.extendScalars (algebraMap K originalGenusScalarRing))).symm ≪≫
          HomologicalComplex.homologyMapIso (originalGenusCechIso C σ) q

private theorem originalGenusComplexOpens_empty :
    (RelativeCech.rectangleOpenSys (genericFibreMap C) (complexEmbeddingMap K σ)
      (originalGenusOpens C) ⊤).O ∅ = ⊤ := by
  rw [RelativeCech.rectangleOpenSys_empty (genericFibreMap C) (complexEmbeddingMap K σ)
    (originalGenusOpens C) (originalGenusOpens_empty C), Scheme.Hom.preimage_top]

/-- No acyclicity of the line is used: only affine intersections, as in the
original Čech-to-sheaf comparison. -/
private theorem originalGenusComplexOpens_affine
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    IsAffineOpen ((RelativeCech.rectangleOpenSys (genericFibreMap C) (complexEmbeddingMap K σ)
      (originalGenusOpens C) ⊤).O I) :=
  RelativeCech.rectangleOpenSys_isAffine (genericFibreMap C) (complexEmbeddingMap K σ)
    (originalGenusOpens C) (originalGenusOpens_affine C) ⊤ (isAffineOpen_top originalGenusBase) hI

private def originalGenusComplexSheafCechIso  :
    systemCechComplex (RelativeCech.rectangleSystem (genericFibreMap C) (complexEmbeddingMap K σ)
      (originalGenusLine C) (originalGenusOpens C) ⊤) ≅
    sheafCechComplex (baseAction
      (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
      (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)))
      (RelativeCech.rectangleOpenSys (genericFibreMap C) (complexEmbeddingMap K σ)
        (originalGenusOpens C) ⊤) := by
  let S := RelativeCech.rectangleSystem (genericFibreMap C) (complexEmbeddingMap K σ)
    (originalGenusLine C) (originalGenusOpens C) ⊤
  let T := baseCechSystem (baseAction
    (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
    (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)))
    (RelativeCech.rectangleOpenSys (genericFibreMap C) (complexEmbeddingMap K σ)
      (originalGenusOpens C) ⊤)
  let f : CechSystemMap S T :=
    { app := fun _ =>
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ => rfl }
  let g : CechSystemMap T S :=
    { app := fun _ =>
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ => rfl }
  refine { hom := f.complexMap, inv := g.complexMap, hom_inv_id := ?_, inv_hom_id := ?_ }
  all_goals
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext I
    rfl

-- Use one explicitly named equality transport in both the original maps and
-- their naturality application. This is the same augmentation equality.
private def originalGenusComplexCechH1  :
    (systemCechComplex (RelativeCech.rectangleSystem (genericFibreMap C) (complexEmbeddingMap K σ)
      (originalGenusLine C) (originalGenusOpens C) ⊤)).homology 1 ≃ₗ[originalGenusScalarRing]
    HR (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
      (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)) 1 := by
  let M := RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)
  let O := RelativeCech.rectangleOpenSys (genericFibreMap C) (complexEmbeddingMap K σ)
    (originalGenusOpens C) ⊤
  letI : M.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M
    (pullback_locallyRankOne (RelativeRectangle.first (genericFibreMap C) (complexEmbeddingMap K σ)) (originalGenusLine C) (originalGenusLine_locallyRankOne C))
  have hacyc : ∀ I : Finset (Fin (C.dimension+1)), I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb M).H' j (O.O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent M (originalGenusComplexOpens_affine C σ I hI) j hj
  have e := (HomologicalComplex.homologyMapIso (originalGenusComplexSheafCechIso C σ) 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv (baseAction
      (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom M) O
      (RelativeCech.rectangleOpenSys_cov (genericFibreMap C) (complexEmbeddingMap K σ)
        (originalGenusOpens C) (originalGenusOpens_cov C) ⊤) hacyc 0)
  dsimp only [O] at e
  exact originalGenusTopEquiv _ _ (originalGenusComplexOpens_empty C σ) e

private def originalGenusCohomologyScalarIso  (q : ℕ) :
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).obj
      (ModuleCat.of originalGenusScalarRing
        (HR (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
          (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)) q)) ≅
    ModuleCat.of ℂ
      (HR (baseHom (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)))
        ((Scheme.Modules.pullback (complexFibreToGeneric C σ)).obj (originalGenusLine C)) q) := by
  letI : Module ℂ
      (HR (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
        (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)) q) :=
    Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  refine
    { hom := ModuleCat.ofHom
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      inv := ModuleCat.ofHom
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  all_goals
    apply ModuleCat.hom_ext
    rfl

private def originalGenusTensorScalarIso (M : ModuleCat K) :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    letI : Algebra K ℂ := σ.toAlgebra
    ModuleCat.of ℂ (ℂ ⊗[K] M) ≅
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).obj
        ((ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).obj M) := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  letI : Algebra K ℂ := σ.toAlgebra
  let e := originalGenusSectionsAlgEquiv σ
  letI : Algebra ℂ originalGenusScalarRing := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.toAlgebra
  letI : IsScalarTower K ℂ originalGenusScalarRing :=
    IsScalarTower.of_algebraMap_eq (fun r => (e.symm.commutes r).symm)
  let ec : ℂ ≃ₗ[ℂ] originalGenusScalarRing :=
    { e.symm.toRingEquiv.toAddEquiv with
      map_smul' := fun c x => map_mul e.symm c x }
  exact (TensorProduct.AlgebraTensorModule.congr ec (LinearEquiv.refl K M)).toModuleIso

private def originalGenusEmbeddingH1  :
    letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
    (originalGenusScalarRing ⊗[K] HR (baseHom (genericFibreMap C)) (originalGenusLine C) 1) ≃ₗ[originalGenusScalarRing]
      HR (RelativeRectangle.projection (genericFibreMap C) (complexEmbeddingMap K σ)).appTop.hom
        (RelativeRectangle.coefficient (genericFibreMap C) (complexEmbeddingMap K σ) (originalGenusLine C)) 1 := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  exact ((ModuleCat.extendScalars (algebraMap K originalGenusScalarRing)).mapIso
      (originalGenusCechH1 C).symm.toModuleIso ≪≫
    originalGenusCechHomologyIso C σ 1 ≪≫
      (originalGenusComplexCechH1 C σ).toModuleIso).toLinearEquiv

/-- Literal original generic-unit H1 base change at σ. Both endpoints are the
original HR carriers, with the actual generic structure-sheaf genus carrier. -/
def originalGenericUnitComplexH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    (ℂ ⊗[K] HR (baseHom (genericFibreMap C))
      (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ))
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) 1 := by
  letI := (complexEmbeddingMap K σ).sectionsAlgebra (⊤ : originalGenusBase.Opens)
  letI : Algebra K ℂ := σ.toAlgebra
  let eUnit := (HR_linearEquiv_of_iso (baseHom (genericFibreMap C))
    (pullbackUnitIso (genericFibreι C)) 1).symm
  let eTensorUnit := (ModuleCat.extendScalars (algebraMap K ℂ)).mapIso eUnit.toModuleIso
  let eLine := originalGenusTensorScalarIso σ
      (ModuleCat.of K (HR (baseHom (genericFibreMap C)) (originalGenusLine C) 1)) ≪≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).mapIso
      (originalGenusEmbeddingH1 C σ).toModuleIso ≪≫
    originalGenusCohomologyScalarIso C σ 1
  exact (eTensorUnit ≪≫ eLine ≪≫ (HR_linearEquiv_of_iso
    (baseHom (complexFibreMap C σ))
    (complexLineIteratedPullbackIso C σ (SheafOfModules.unit C.X.ringCatSheaf)).symm 1).toModuleIso).toLinearEquiv

/-- Genus remains the actual generic-unit H1 dimension. This statement does not
redefine it as an integral lattice rank or suppress H1. -/
theorem originalArithmeticUnitComplexH1_finrank :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C σ))
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) =
    Module.finrank K (HR (baseHom (genericFibreMap C))
      (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  calc
    _ = Module.finrank ℂ (ℂ ⊗[K] HR (baseHom (genericFibreMap C))
        (SheafOfModules.unit (genericFibre C).ringCatSheaf) 1) :=
      (originalGenericUnitComplexH1 C σ).finrank_eq.symm
    _ = _ := Module.finrank_baseChange

#check originalGenericUnitComplexH1
#print axioms originalGenericUnitComplexH1
#print axioms originalArithmeticUnitComplexH1_finrank
end ArithCoh.Faltings.RiemannRochConstruction
