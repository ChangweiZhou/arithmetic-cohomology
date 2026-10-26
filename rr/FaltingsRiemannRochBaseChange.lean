import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.TwistGeneration.KernelSequences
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

private def arithmeticStandardOpens : OpenSys C.X.toTopCat (Fin (C.dimension+1)) where
  O I := C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O I
  union I J := by
    rw [(pnSys (𝓞 K) C.dimension).union, Scheme.Hom.preimage_inf]

private theorem arithmeticStandardOpens_empty :
    (arithmeticStandardOpens C).O ∅ = ⊤ := by
  change C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O ∅ = ⊤
  rw [pnSys_empty, Scheme.Hom.preimage_top]

private theorem arithmeticStandardOpens_cov :
    (arithmeticStandardOpens C).O ∅ ≤ ⨆ i, (arithmeticStandardOpens C).O {i} := by
  change C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O ∅ ≤
    ⨆ i, C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O {i}
  rw [← Scheme.Hom.preimage_iSup]
  exact C.embedding.preimage_mono (pnSys_cov (R := 𝓞 K) (N := C.dimension))

private theorem arithmeticStandardOpens_affine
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

private def arithmeticCechH0 (L : C.X.Modules) :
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

private abbrev embeddingBase := Spec (CommRingCat.of ℂ)
private abbrev embeddingScalarRing := Γ(embeddingBase, ⊤)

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
    A ≃ₗ[R] RH ρ q ⊤ :=
  Eq.mp (congrArg (fun V => A ≃ₗ[R] RH ρ q V) h) e

private def complexFibreCechH0 (L : C.X.Modules) :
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

private def embeddingTensorScalarIso (M : ModuleCat (𝓞 K)) :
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
private def directToOriginalComplexH (L : C.X.Modules) (q : ℕ) :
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


section OriginalConnectingRepresentative

open ArithCoh.CechRes CategoryTheory.Abelian

private theorem arithmeticCechConnectingRepresentative
    (S : ShortComplex (Sh C.X.toTopCat)) (hS : S.ShortExact)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ S.X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ S.X₂)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ S.X₁)
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ S.f = dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ S.g = dK (arithmeticStandardOpens C) 0 ≫ q) :
    ExtRes.extMap (ArithCoh.CechRes.K (arithmeticStandardOpens C))
      (dK (arithmeticStandardOpens C)) (dK_dK (arithmeticStandardOpens C))
      (epi_π (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C)) 0 c hc =
        (Ext.mk₀ q).comp hS.extClass (zero_add 1) := by
  let O := arithmeticStandardOpens C
  let P := ArithCoh.CechRes.K O
  let d := dK O
  let dd := dK_dK O
  let hepi := epi_π O (arithmeticStandardOpens_cov C)
  let l := ExtRes.lift P d dd hepi 1 c
    (ExtRes.ι_comp_eq_zero P d dd hepi 0 c hc)
  have hleft : ExtRes.ι P d dd 0 ≫ b = l ≫ S.f := by
    letI := hepi 1
    apply (cancel_epi (ExtRes.π P d dd 1)).1
    rw [← Category.assoc, ExtRes.π_ι]
    rw [← Category.assoc]
    change d 1 ≫ b = (ExtRes.π P d dd 1 ≫ l) ≫ S.f
    rw [ExtRes.π_lift]
    exact hcb.symm
  let t : ExtRes.S P d dd 0 ⟶ S :=
    { τ₁ := l
      τ₂ := b
      τ₃ := q
      comm₁₂ := hleft.symm
      comm₂₃ := hbq }
  have hn := extClass_naturality (ExtRes.S_shortExact P d dd hepi 0) hS t
  simpa only [ExtRes.extMap, ExtRes.Φ, ExtRes.E, Ext.mk₀_id_comp] using hn

end OriginalConnectingRepresentative

/- SOURCE-ONLY INSERTION FRAGMENT.
Place inside ArithCoh.Faltings.RiemannRochConstruction, after the existing
private arithmeticCechConnectingRepresentative. Its proof/owner is not copied.
Required existing imports beyond the basechange file:
  RequestProject.DRR.Divisor.RelativeCartierCore
  RequestProject.DRR.Divisor.SheafLinearH0ExactCore
  RequestProject.TwistGeneration.KernelSequences
This fragment is not a completed δ square or an accepted module. -/

open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian

/-- Actual affine-cover lifts for the original insertion sequence. All lift
hypotheses required by arithmeticCechConnectingRepresentative are constructed
from the original lower line's affine acyclicity and the actual exact sequence. -/
private theorem arithmeticOriginalInsertionCechLifts
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    ∀ q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ S.X₃,
      ∃ (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ S.X₂)
        (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ S.X₁),
        dK (arithmeticStandardOpens C) 2 ≫ c = 0 ∧
        c ≫ S.f = dK (arithmeticStandardOpens C) 1 ≫ b ∧
        b ≫ S.g = dK (arithmeticStandardOpens C) 0 ≫ q := by
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
  dsimp only
  intro q
  have hS : S.ShortExact := by
    haveI := closedImmersion_unit_epi E.ι N hN
    exact ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  letI := hS.mono_f
  let A := twistDown E.ι N
  have hA : LocallyRankOne A := locallyRankOne_twistDown E.ι N E.cartier hN
  letI : A.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames A hA
  have hacyc : ∀ I : Finset (Fin (C.dimension + 1)), I.Nonempty →
      ∀ j, 0 < j → Subsingleton (S.X₁.H' j ((arithmeticStandardOpens C).O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent A
      (arithmeticStandardOpens_affine C I hI) j hj
  let O := arithmeticStandardOpens C
  have hzero : (Ext.mk₀ (dK O 0 ≫ q)).comp hS.extClass (zero_add 1) = 0 :=
    ArithCoh.CechRes.ext_K_eq_zero O hacyc 0 1 (by decide) _
  obtain ⟨b₀, hb₀⟩ := Ext.covariant_sequence_exact₃ (ArithCoh.CechRes.K O 1)
    hS (Ext.mk₀ (dK O 0 ≫ q)) (zero_add 1) hzero
  obtain ⟨b, hb⟩ := (Ext.mk₀_bijective (ArithCoh.CechRes.K O 1) S.X₂).2 b₀
  have hbq : b ≫ S.g = dK O 0 ≫ q := by
    apply (Ext.mk₀_bijective (ArithCoh.CechRes.K O 1) S.X₃).1
    rw [← Ext.mk₀_comp_mk₀, hb]
    exact hb₀
  have hz : (dK O 1 ≫ b) ≫ S.g = 0 := by
    rw [Category.assoc, hbq, ← Category.assoc, dK_dK, zero_comp]
  let c := hS.exact.lift (dK O 1 ≫ b) hz
  have hcb : c ≫ S.f = dK O 1 ≫ b := hS.exact.lift_f _ _
  have hc : dK O 2 ≫ c = 0 := by
    apply (cancel_mono S.f).1
    rw [zero_comp, Category.assoc, hcb, ← Category.assoc, dK_dK, zero_comp]
  exact ⟨b, c, hc, hcb, hbq⟩

/- The δ-transport continuation must apply the existing representative theorem
above to these actual lifts, then their ORIGINAL tensor/unit images. The
remaining class-projection and quotient endpoint equalities must be proved;
no equality or IsIso κ premise is inserted here. -/

/-- The original representative theorem, now on the actual insertion and with
its degree-zero free-Yoneda augmentation retained. -/
private theorem arithmeticOriginalInsertionCechClass
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶
      (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g =
      dK (arithmeticStandardOpens C) 0 ≫ q) :
    letI := closedImmersion_unit_epi E.ι N hN
    cechClassHom (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) 0 c hc =
      (Ext.mk₀ ((k0Iso (arithmeticStandardOpens C)).hom ≫ q)).comp
        (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).extClass
        (zero_add 1) := by
  letI := closedImmersion_unit_epi E.ι N hN
  rw [cechClassHom, arithmeticCechConnectingRepresentative C _
    (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _) q b c hc hcb hbq,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- The existing scalar-extension comparison on the literal quotient class of
an original Cech cocycle. Its image cycle is built with the SAME preservation
isomorphism used in arithmeticEmbeddingCechHomologyIso, not an extra comparison. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_cycle
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 1).moduleCatLeftHomologyData.K),
      (arithmeticEmbeddingCechHomologyIso C σ L hL 1).hom
        (a ⊗ₜ[𝓞 K] (A.sc 1).moduleCatHomologyIso.inv
          ((A.sc 1).moduleCatLeftHomologyData.π c)) =
        B.homologyπ 1
          (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
            (((A.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv
              (a ⊗ₜ[𝓞 K] c))) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 1).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hh : F.map (A.sc 1).moduleCatHomologyIso.inv ≫
      ((A.sc 1).mapHomologyIso F).inv = (h.map F).homologyIso.inv := by
    rw [h.mapHomologyIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
    rw [← Category.assoc, ← Functor.map_comp]
    change F.map ((A.sc 1).moduleCatHomologyIso.inv ≫
      (A.sc 1).moduleCatHomologyIso.hom) ≫ _ = _
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
  have hπ := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).π_comp_homologyIso_inv
  change (h.map F).homologyIso.inv (a ⊗ₜ[𝓞 K] h.π c) =
    ((A.sc 1).map F).homologyπ ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)) at hπ
  change HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
    (((F.map (A.sc 1).moduleCatHomologyIso.inv) ≫
      ((A.sc 1).mapHomologyIso F).inv) (a ⊗ₜ[𝓞 K] h.π c)) = _
  rw [hh]
  have hπmap := congrArg
    (fun y => HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 1 y) hπ
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.homologyπ_naturality (arithmeticEmbeddingCechIso C σ L hL).hom 1)
  exact hπmap.trans hn

/-- The same target cycle has exactly the accepted original cochain tensor
image as its underlying cocycle. No scalar or alternative map is inserted. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_cycle_cochain
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 1).moduleCatLeftHomologyData.K),
      B.iCycles 1
        (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
          (((A.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv
            (a ⊗ₜ[𝓞 K] c))) =
      (arithmeticEmbeddingCechIso C σ L hL).hom.f 1
        (a ⊗ₜ[𝓞 K] (A.sc 1).moduleCatLeftHomologyData.i c) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : embeddingBase.Opens)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 1).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hi := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).cyclesIso_inv_comp_iCycles
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.cyclesMap_i (arithmeticEmbeddingCechIso C σ L hL).hom 1)
  exact hn.trans (congrArg ((arithmeticEmbeddingCechIso C σ L hL).hom.f 1) hi)

local macro "originalFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)
local macro "originalFullPositivePi%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechPositiveHomologyQuotient_π)

/-- The original arithmetic H1 comparison evaluates its original cycle to the
accepted Cech-to-Ext class, with only the existing whole-curve augmentation cast. -/
private theorem arithmeticCechH1_original_cycle_class
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (c : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).cycles 1) :
    arithmeticCechH1 C L hL
        ((systemCechComplex (RelativeCech.curveSystem C.f L
          (arithmeticStandardOpens C))).homologyπ 1 c) =
      (show (modAb L).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸
        baseCechClass (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
          (arithmeticStandardOpens_cov C) 0
          (originalFullCycle% (baseAction (baseHom C.f) L)
            (arithmeticStandardOpens C) 1
            (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 1 c))) := by
  letI : L.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L hL
  let O := arithmeticStandardOpens C
  let ρ := baseAction (baseHom C.f) L
  let hacyc := fun I hI j hj =>
    affine_Hq_subsingleton_of_isQuasicoherent L
      (arithmeticStandardOpens_affine C I hI) j hj
  let A := systemCechComplex (RelativeCech.curveSystem C.f L O)
  let B := sheafCechComplex ρ O
  let d := HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 1 c
  have hπ : HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 1
      (A.homologyπ 1 c) = B.homologyπ 1 d :=
    congrArg (fun v => v c)
      (HomologicalComplex.homologyπ_naturality (arithmeticSheafCechIso C L).hom 1)
  have hclass : fullCechPositiveHomologyEquiv ρ O
      (arithmeticStandardOpens_cov C) hacyc 0
      (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 1
        (A.homologyπ 1 c)) =
      baseCechClass ρ O (arithmeticStandardOpens_cov C) 0
        (originalFullCycle% ρ O 1 d) := by
    rw [hπ]
    simp only [fullCechPositiveHomologyEquiv, LinearEquiv.trans_apply]
    have hq := congrArg
      (fun y : baseCechCycles ρ O 2 ⧸ LinearMap.range (baseCechBoundary ρ O 1) =>
        baseCechCohomologyEquiv ρ O (arithmeticStandardOpens_cov C) hacyc 0 y)
      (originalFullPositivePi% ρ O 0 d)
    have hm : baseCechCohomologyEquiv ρ O (arithmeticStandardOpens_cov C) hacyc 0
        (Submodule.Quotient.mk (originalFullCycle% ρ O 1 d)) =
      baseCechClass ρ O (arithmeticStandardOpens_cov C) 0
        (originalFullCycle% ρ O 1 d) :=
      baseCechCohomologyEquiv_mk ρ O (arithmeticStandardOpens_cov C) hacyc 0
        (originalFullCycle% ρ O 1 d)
    exact hq.trans hm
  have htop := congrArg
    (fun y : (modAb L).H' 1 (O.O ∅) =>
      (show (modAb L).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸ y)) hclass
  simpa only [arithmeticCechH1, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
    using htop



end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechLifts

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechClass

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle_cochain

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_original_cycle_class
