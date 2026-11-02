import FaltingsOrderedRelativeCechComparison
import FaltingsComplexFibreCanonicalOpenSys
import FaltingsRelativeRectangleOpenSys
import FaltingsRRFullCechCohomologyCompatibility
import FaltingsRROriginalCechNaturality
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.PNCohomology.CohomologyIsoCore
import RequestProject.BaseLinear.ExtClassNaturalityCore
import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Internal fixed-embedding component of arithmetic RR. This uses the existing
chain comparison; it does not open a relative-family cohomology project or claim
that the determinant metric square has been proved. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

def arithmeticStandardOpens : OpenSys C.X.toTopCat (Fin (C.dimension+1)) where
  O I := C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O I
  union I J := by
    rw [(pnSys (𝓞 K) C.dimension).union, Scheme.Hom.preimage_inf]

theorem arithmeticStandardOpens_empty :
    (arithmeticStandardOpens C).O ∅ = ⊤ := by
  change C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O ∅ = ⊤
  rw [pnSys_empty, Scheme.Hom.preimage_top]

theorem arithmeticStandardOpens_cov :
    (arithmeticStandardOpens C).O ∅ ≤ ⨆ i, (arithmeticStandardOpens C).O {i} := by
  change C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O ∅ ≤
    ⨆ i, C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O {i}
  rw [← Scheme.Hom.preimage_iSup]
  exact C.embedding.preimage_mono (pnSys_cov (R := 𝓞 K) (N := C.dimension))

theorem arithmeticStandardOpens_affine
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    IsAffineOpen ((arithmeticStandardOpens C).O I) := by
  letI : IsClosedImmersion C.embedding := C.closed
  exact (isAffineOpen_stdInter (R := 𝓞 K) (N := C.dimension) hI).preimage C.embedding

private theorem arithmeticStandardOpens_quasicoherent
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    (L.restrict (arithmeticStandardOpens_affine C I hI).fromSpec).IsQuasicoherent := by
  let hU := arithmeticStandardOpens_affine C I hI
  haveI : ((Scheme.Modules.pullback hU.fromSpec).obj L).IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne hU.fromSpec L hL)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(C.X,
    (arithmeticStandardOpens C).O I)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app L).symm inferInstance

private def arithmeticSectionEquiv (L : C.X.Modules) (U : C.X.Opens) :
    letI := C.f.sectionsAlgebra U
    letI : Module (𝓞 K) Γ(L,U) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X,U))
    Γ(L,U) ≃ₗ[𝓞 K] RSec (baseAction (baseHom C.f) L) U := by
  letI := C.f.sectionsAlgebra U
  letI : Module (𝓞 K) Γ(L,U) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X,U))
  exact { Equiv.refl _ with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def arithmeticSheafCechIso (L : C.X.Modules) :
    systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C)) ≅
      sheafCechComplex (baseAction (baseHom C.f) L) (arithmeticStandardOpens C) := by
  let f : CechSystemMap (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
      (baseCechSystem (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)) :=
    { app := fun I => by
        letI := C.f.sectionsAlgebra ((arithmeticStandardOpens C).O I)
        letI : Module (𝓞 K) Γ(L, (arithmeticStandardOpens C).O I) :=
          Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
        exact (arithmeticSectionEquiv C L ((arithmeticStandardOpens C).O I)).toLinearMap
      naturality := fun _ _ => rfl }
  let g : CechSystemMap
      (baseCechSystem (baseAction (baseHom C.f) L) (arithmeticStandardOpens C))
      (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C)) :=
    { app := fun I => by
        letI := C.f.sectionsAlgebra ((arithmeticStandardOpens C).O I)
        letI : Module (𝓞 K) Γ(L, (arithmeticStandardOpens C).O I) :=
          Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
        exact (arithmeticSectionEquiv C L ((arithmeticStandardOpens C).O I)).symm.toLinearMap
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

def arithmeticCechH0 (L : C.X.Modules) :
    (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).homology 0 ≃ₗ[𝓞 K] HR (baseHom C.f) L 0 := by
  have e := (HomologicalComplex.homologyMapIso (arithmeticSheafCechIso C L) 0).toLinearEquiv.trans
    (fullCechZeroHomologyEquiv (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
      (arithmeticStandardOpens_cov C))
  simpa only [arithmeticStandardOpens_empty] using e

private def arithmeticCechH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).homology 1 ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 := by
  letI : L.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L hL
  have hacyc : ∀ I : Finset (Fin (C.dimension+1)), I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb L).H' j ((arithmeticStandardOpens C).O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent L (arithmeticStandardOpens_affine C I hI) j hj
  have e := (HomologicalComplex.homologyMapIso (arithmeticSheafCechIso C L) 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
      (arithmeticStandardOpens_cov C) hacyc 0)
  simpa only [arithmeticStandardOpens_empty] using e

abbrev embeddingBase := Spec (CommRingCat.of ℂ)
abbrev embeddingScalarRing := Γ(embeddingBase, ⊤)

def embeddingSectionsAlgEquiv :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    embeddingScalarRing ≃ₐ[𝓞 K] ℂ := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  refine { (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv with
    commutes' := ?_ }
  intro r
  have h := Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (σ.comp (algebraMap (𝓞 K) K)))
  rw [← complexArithmeticBaseMap_eq_spec] at h
  change ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫
    (complexArithmeticBaseMap K σ).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) r = _
  rw [h]
  simp
  rfl

theorem embeddingSections_flat :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    Module.Flat (𝓞 K) embeddingScalarRing := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  exact Module.Flat.of_linearEquiv (embeddingSectionsAlgEquiv σ).toLinearEquiv

theorem embeddingExtension_additive :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).Additive := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  constructor
  intro M N f g
  apply ModuleCat.hom_ext
  exact LinearMap.baseChange_add (A := embeddingScalarRing) f.hom g.hom

theorem embeddingExtension_preservesHomology :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).PreservesHomology := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI : Module.Flat (𝓞 K) embeddingScalarRing := embeddingSections_flat σ
  letI := embeddingExtension_additive σ
  apply ((Functor.exact_tfae
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing))).out 1 2).mp
  intro S hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.lTensor_exact embeddingScalarRing hS

/-- The actual fixed-embedding chain comparison for the original arithmetic
line on the original curve. It is the accepted tensor comparison, specialized
without an independently supplied cover, finite model, or cohomology map. -/
def arithmeticEmbeddingCechIso (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    ((ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))) ≅
      systemCechComplex (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
        L (arithmeticStandardOpens C) ⊤) :=
  RelativeCech.cechComplexIso C.f (complexArithmeticBaseMap K σ) L
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L hL) ⊤ (isAffineOpen_top embeddingBase)

/-- The fixed embedding commutes with the actual Čech homology, in particular
both degrees entering the determinant. The map is induced by the original
cochain tensor comparison, not selected from an abstract vector-space isomorphism. -/
def arithmeticEmbeddingCechHomologyIso (L : C.X.Modules) (hL : LocallyRankOne L)
    (q : ℕ) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).obj
      ((systemCechComplex (RelativeCech.curveSystem C.f L
        (arithmeticStandardOpens C))).homology q) ≅
      (systemCechComplex (RelativeCech.rectangleSystem C.f
        (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homology q := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  exact (((systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).sc q).mapHomologyIso
        (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing))).symm ≪≫
          HomologicalComplex.homologyMapIso (arithmeticEmbeddingCechIso C σ L hL) q

/-- The target is the direct complex fibre's entire cohomology problem, not
an affine replacement for the proper curve. -/
theorem arithmeticEmbeddingCech_augmentation :
    (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤).O ∅ = ⊤ := by
  rw [RelativeCech.rectangleOpenSys_empty C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_empty C), Scheme.Hom.preimage_top]

/-- No acyclicity of the line is used: only affine intersections, as in the
original Čech-to-sheaf comparison. -/
theorem arithmeticEmbeddingCech_affine
    (I : Finset (Fin (C.dimension+1))) (hI : I.Nonempty) :
    IsAffineOpen ((RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤).O I) :=
  RelativeCech.rectangleOpenSys_isAffine C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C) ⊤ (isAffineOpen_top embeddingBase) hI

private def complexFibreSheafCechIso (L : C.X.Modules) :
    systemCechComplex (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
      L (arithmeticStandardOpens C) ⊤) ≅
    sheafCechComplex (baseAction
      (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤) := by
  let S := RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
    L (arithmeticStandardOpens C) ⊤
  let T := baseCechSystem (baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
    (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤)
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
private def originalCechTopEquiv
    {X : TopCat.{0}} {R : Type} [CommRing R]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (q : ℕ) {A : Type} [AddCommGroup A] [Module R A]
    {U : TopologicalSpace.Opens X} (h : U = ⊤) (e : A ≃ₗ[R] RH ρ q U) :
    A ≃ₗ[R] RH ρ q ⊤ := h ▸ e

def complexFibreCechH0 (L : C.X.Modules) :
    (systemCechComplex (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
      L (arithmeticStandardOpens C) ⊤)).homology 0 ≃ₗ[embeddingScalarRing]
    HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) 0 := by
  have e := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 0).toLinearEquiv.trans
    (fullCechZeroHomologyEquiv (baseAction
      (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤)
      (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤))
  exact originalCechTopEquiv _ _ (arithmeticEmbeddingCech_augmentation C σ) e

private def complexFibreCechH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    (systemCechComplex (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
      L (arithmeticStandardOpens C) ⊤)).homology 1 ≃ₗ[embeddingScalarRing]
    HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) 1 := by
  let M := RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  letI : M.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L hL)
  have hacyc : ∀ I : Finset (Fin (C.dimension+1)), I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb M).H' j (O.O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent M (arithmeticEmbeddingCech_affine C σ I hI) j hj
  have e := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv (baseAction
      (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M) O
      (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤) hacyc 0)
  dsimp only [O] at e
  exact originalCechTopEquiv _ _ (arithmeticEmbeddingCech_augmentation C σ) e

def complexFibreCohomologyScalarIso (L : C.X.Modules) (q : ℕ) :
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).obj
      (ModuleCat.of embeddingScalarRing
        (HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
          (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) q)) ≅
    ModuleCat.of ℂ
      (HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
        (directComplexLine C σ L) q) := by
  letI : Module ℂ
      (HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
        (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) q) :=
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

def embeddingTensorScalarIso (M : ModuleCat (𝓞 K)) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    ModuleCat.of ℂ (ℂ ⊗[𝓞 K] M) ≅
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).obj
        ((ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).obj M) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  let e := embeddingSectionsAlgEquiv σ
  letI : Algebra ℂ embeddingScalarRing := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.toAlgebra
  letI : IsScalarTower (𝓞 K) ℂ embeddingScalarRing :=
    IsScalarTower.of_algebraMap_eq (fun r => (e.symm.commutes r).symm)
  let ec : ℂ ≃ₗ[ℂ] embeddingScalarRing :=
    { e.symm.toRingEquiv.toAddEquiv with
      map_smul' := fun c x => map_mul e.symm c x }
  exact (TensorProduct.AlgebraTensorModule.congr ec (LinearEquiv.refl (𝓞 K) M)).toModuleIso

/-- Canonical scalar extension of actual arithmetic H⁰ at the fixed embedding.
Both ends are original sheaf cohomology; the map is induced by the constructed
Čech tensor map and the original Čech-to-Ext class maps. -/
def arithmeticEmbeddingH0 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    (embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) L 0) ≃ₗ[embeddingScalarRing]
      HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
        (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) 0 := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  exact ((ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).mapIso
      (arithmeticCechH0 C L).symm.toModuleIso ≪≫
    arithmeticEmbeddingCechHomologyIso C σ L hL 0 ≪≫
      (complexFibreCechH0 C σ L).toModuleIso).toLinearEquiv

/-- Canonical scalar extension of the full actual arithmetic H¹. No H¹ term is
removed, assumed zero, or replaced by a formal constant summand. -/
def arithmeticEmbeddingH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    (embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) L 1) ≃ₗ[embeddingScalarRing]
      HR (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
        (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L) 1 := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  exact ((ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).mapIso
      (arithmeticCechH1 C L hL).symm.toModuleIso ≪≫
    arithmeticEmbeddingCechHomologyIso C σ L hL 1 ≪≫
      (complexFibreCechH1 C σ L hL).toModuleIso).toLinearEquiv

/-- Actual complex H⁰ base change, using the canonical Spec-Γ identification
and the original direct pullback line, not a coordinate vector space. -/
def arithmeticComplexH0 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) L 0) ≃ₗ[ℂ]
      HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
        (directComplexLine C σ L) 0 := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  exact (embeddingTensorScalarIso σ (ModuleCat.of (𝓞 K) (HR (baseHom C.f) L 0)) ≪≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).mapIso
      (arithmeticEmbeddingH0 C σ L hL).toModuleIso ≪≫
    complexFibreCohomologyScalarIso C σ L 0).toLinearEquiv

/-- Actual complex H¹ base change. The cohomology carrier and scalar action
are those of the original complex fibre, and full H¹ remains present. -/
def arithmeticComplexH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) L 1) ≃ₗ[ℂ]
      HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
        (directComplexLine C σ L) 1 := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  exact (embeddingTensorScalarIso σ (ModuleCat.of (𝓞 K) (HR (baseHom C.f) L 1)) ≪≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).mapIso
      (arithmeticEmbeddingH1 C σ L hL).toModuleIso ≪≫
    complexFibreCohomologyScalarIso C σ L 1).toLinearEquiv

/-- The literal pullback-pasting map carries direct-fibre cohomology to the
original iterated complex fibre. This is only composition of existing sheaf
isomorphism and closed-immersion cohomology transports. -/
def directToOriginalComplexH (L : C.X.Modules) (q : ℕ) :
    HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) q := by
  let i := (complexFibreDirectIso C σ).hom
  let N := directComplexLine C σ L
  haveI : IsIso ((Scheme.Modules.restrictAdjunction i).unit.app N) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have hU : i ''ᵁ (i ⁻¹ᵁ U) = U := by
      apply TopologicalSpace.Opens.ext
      exact Set.image_preimage_eq U i.homeomorph.surjective
    haveI : IsIso (homOfLE (i.image_preimage_le U)) := by
      have heq : homOfLE (i.image_preimage_le U) = eqToHom hU := Subsingleton.elim _ _
      rw [heq]
      infer_instance
    infer_instance
  let e₀ := HR_linearEquiv_of_iso
    (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
    (asIso ((Scheme.Modules.restrictAdjunction i).unit.app N)) q
  let e₁ := closedImmersion_sheafH_over_linearEquiv i (N.restrict i) q
    (complexFibreMap C σ)
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ))
    (complexFibreDirectIso_hom_snd C σ)
  let e₂ := HR_linearEquiv_of_iso (baseHom (complexFibreMap C σ))
    ((Scheme.Modules.restrictFunctorIsoPullback i).app N ≪≫
      complexLineDirectBaseChangeIso C σ L) q
  exact (e₀.trans e₁).trans e₂

/-- The fixed-embedding H⁰ map on exactly the original complex line used by
point insertion. No norm or cohomology comparison is supplied as a hypothesis. -/
def arithmeticPointH0 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) L 0) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 0 := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  exact (arithmeticComplexH0 C σ L hL).trans (directToOriginalComplexH C σ L 0)

/-- The same original-fibre map in degree one retains full sheaf H¹. -/
def arithmeticPointH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) L 1) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 1 := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  exact (arithmeticComplexH1 C σ L hL).trans (directToOriginalComplexH C σ L 1)

section OriginalInsertionNaturality

variable {L L' : C.X.Modules} (u : L ⟶ L')

private def arithmeticOriginalSystemMap :
    CechSystemMap (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
      (RelativeCech.curveSystem C.f L' (arithmeticStandardOpens C)) where
  app I := by
    letI := C.f.sectionsAlgebra ((arithmeticStandardOpens C).O I)
    letI : Module (𝓞 K) Γ(L, (arithmeticStandardOpens C).O I) :=
      Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
    letI : Module (𝓞 K) Γ(L', (arithmeticStandardOpens C).O I) :=
      Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
    exact
      { toFun := u.app ((arithmeticStandardOpens C).O I)
        map_add' := map_add _
        map_smul' := fun r x =>
          (u.val.app (op ((arithmeticStandardOpens C).O I))).hom.map_smul
            (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I) r) x }
  naturality h x := by
    exact congrArg (fun v => v x) (u.mapPresheaf.naturality
      (homOfLE ((arithmeticStandardOpens C).anti h)).op)

private def arithmeticRectangleSystemMap :
    CechSystemMap
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
        L (arithmeticStandardOpens C) ⊤)
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
        L' (arithmeticStandardOpens C) ⊤) where
  app I := by
    let U := RelativeRectangle.rectangle C.f (complexArithmeticBaseMap K σ)
      ((arithmeticStandardOpens C).O I) ⊤
    let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
    let a := (p.appLE ⊤ U inf_le_right).hom
    letI : Module embeddingScalarRing Γ(RelativeRectangle.coefficient C.f
      (complexArithmeticBaseMap K σ) L, U) := Module.compHom _ a
    letI : Module embeddingScalarRing Γ(RelativeRectangle.coefficient C.f
      (complexArithmeticBaseMap K σ) L', U) := Module.compHom _ a
    exact
      { toFun := ((Scheme.Modules.pullback
          (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).app U
        map_add' := map_add _
        map_smul' := fun r x =>
          (((Scheme.Modules.pullback
            (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).val.app (op U)).hom.map_smul
              (a r) x }
  naturality h x := by
    exact congrArg (fun v => v x)
      (((Scheme.Modules.pullback
        (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).mapPresheaf.naturality
        (homOfLE (inf_le_inf
          ((RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)).preimage_mono
            ((arithmeticStandardOpens C).anti h)) le_rfl)).op)

private theorem complexFibreSheafCechIso_naturality :
    (arithmeticRectangleSystemMap C σ u).complexMap ≫
      (complexFibreSheafCechIso C σ L').hom =
    (complexFibreSheafCechIso C σ L).hom ≫
      sheafCechComplexMap
        (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
          (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
        (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
          (arithmeticStandardOpens C) ⊤)
        (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
          (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'))
        ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u))
        (toSheaf_map_baseAct_comm _ _) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext I
  rfl

-- Equality transport at the original augmentation open commutes with the
-- original cohomology morphism. This changes no comparison map.
private theorem originalCechTopTransport
    {X : TopCat.{0}} {R : Type} [CommRing R]
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (ρ' : SheafRAction R G) (f : F ⟶ G)
    (q : ℕ) {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (U : TopologicalSpace.Opens X) (h : U = ⊤)
    (e : A ≃ₗ[R] RH ρ q U) (e' : B ≃ₗ[R] RH ρ' q U)
    (g : A → B) (x : A)
    (hn : e' (g x) = H'map f q U (e x)) :
    originalCechTopEquiv ρ' q h e' (g x) =
      H'map f q ⊤ (originalCechTopEquiv ρ q h e x) := by
  subst U
  exact hn

private theorem complexFibreCechH0_naturality
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homology 0) :
    complexFibreCechH0 C σ L'
      (HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 0 x) =
      H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u)) 0 ⊤ (complexFibreCechH0 C σ L x) := by
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 0)
    (complexFibreSheafCechIso_naturality C σ u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechZeroHomologyEquiv_naturality
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'))
    (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤)
    (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤)
    ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) (toSheaf_map_baseAct_comm _ _)
    (HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 0 x)
  rw [← hx] at hn
  exact originalCechTopTransport _ _ _ 0 _ (arithmeticEmbeddingCech_augmentation C σ)
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 0).toLinearEquiv.trans
      (fullCechZeroHomologyEquiv _ _ _))
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L') 0).toLinearEquiv.trans
      (fullCechZeroHomologyEquiv _ _ _)) _ x hn

private theorem complexFibreCechH1_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homology 1) :
    complexFibreCechH1 C σ L' hL'
      (HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 1 x) =
      H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u)) 1 ⊤ (complexFibreCechH1 C σ L hL x) := by
  let M := RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L
  let M' := RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  letI : M.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L hL)
  letI : M'.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M'
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L' hL')
  let hacyc := fun I hI j hj => affine_Hq_subsingleton_of_isQuasicoherent M
    (arithmeticEmbeddingCech_affine C σ I hI) j hj
  let hacyc' := fun I hI j hj => affine_Hq_subsingleton_of_isQuasicoherent M'
    (arithmeticEmbeddingCech_affine C σ I hI) j hj
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 1)
    (complexFibreSheafCechIso_naturality C σ u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechPositiveHomologyEquiv_naturality
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M)
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M')
    O (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤) hacyc hacyc'
    ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) (toSheaf_map_baseAct_comm _ _)
    0 (HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 1 x)
  rw [← hx] at hn
  exact originalCechTopTransport _ _ _ 1 _ (arithmeticEmbeddingCech_augmentation C σ)
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 1).toLinearEquiv.trans
      (fullCechPositiveHomologyEquiv _ _ _ hacyc 0))
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L') 1).toLinearEquiv.trans
      (fullCechPositiveHomologyEquiv _ _ _ hacyc' 0)) _ x hn


end OriginalInsertionNaturality
end ArithCoh.Faltings.RiemannRochConstruction
