import FaltingsRROriginalCartierTotalTraceHR
import RequestProject.SerreLambda.CommonTwistFiniteModelComparison

/-! SOURCE ONLY / UNCOMPILED. The original common H1 receiver is the
scalar extension of the actual common augmentation followed by the original
Cech cycle/boundary quotient, commonCechTruncationH1, and arithmeticPointH1.
The only homotopy used is arithmeticCommonTwistModelLift_homotopy. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.DRR.Divisor ArithCoh.Projective
open scoped Classical TensorProduct nonZeroDivisors
local macro "augmentationFiniteHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "augmentationTotalHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierTotalTraceHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "MI" => commonCechFiniteModel C₀ I hI
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map u
local instance : (GI).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (GO).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "ρ" => baseAction (pnBase R C.dimension) GI
local notation "U" => pnSys R C.dimension
local notation "A" => sheafCechComplex ρ U
local notation "AZ" => sheafCechComplexZ ρ U
local notation "T" => commonTwistTotalCech R C.dimension GI GO f C.dimension_pos
local notation "S" => fullCechShortComplex ρ U 0
local notation "B" => (BC).obj (serreTranslatedFiniteModel MI 0)
local notation "z" => (augmentationTotalHR% cartierPrimalFiniteZeroIso) σ MI

/-- Retain the actual integer-extension coordinates before the original
full-Cech short-complex coordinate. Neither factor changes a differential sign. -/
private def originalCartierCommonCechH1ScIso : (AZ).sc 1 ≅ S := by
  let e := ComplexShape.embeddingUpNat
  refine (ShortComplex.isoMk
    ((A).extendXIso e (i := 0) rfl)
    ((A).extendXIso e (i := 1) rfl)
    ((A).extendXIso e (i := 2) rfl) ?_ ?_) ≪≫ fullCechShortComplexIso ρ U 0
  · change ((A).extendXIso e (i := 0) rfl).hom ≫ (A).d 0 1 =
      ((A).extend e).d 0 1 ≫ ((A).extendXIso e (i := 1) rfl).hom
    rw [(A).extend_d_eq e (i := 0) (j := 1) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change ((A).extendXIso e (i := 1) rfl).hom ≫ (A).d 1 2 =
      ((A).extend e).d 1 2 ≫ ((A).extendXIso e (i := 2) rfl).hom
    rw [(A).extend_d_eq e (i := 1) (j := 2) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Actual scalar-extended Cech H1 to original complex-fibre H1. The quotient
is the original full cycle/boundary quotient, before any finite-model inverse. -/
def originalCartierCommonCechPointH1 : ((BC).obj AZ).homology 1 ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ I) 1 :=
  (ShortComplex.homologyMapIso
    ((F).mapShortComplex.mapIso (originalCartierCommonCechH1ScIso C E))).toLinearEquiv.trans
    (((S).moduleCatLeftHomologyData.map F).homologyIso.toLinearEquiv.trans
      (((commonCechTruncationH1 C₀ I hI).baseChange R ℂ _ _).trans
        (arithmeticPointH1 C₀ σ I hI)))

private def originalCartierCommonModelToFullComplex : B ⟶ (BC).obj AZ :=
  (z).hom ≫ (BC).map (commonCechModelToFullZ C₀ I MI)

/-- Read the ACTUAL model map in the original full-Cech homology data.
The induced map is exactly the scalar extension of (MI).toC.H1map. -/
private def originalCartierCommonModelH1MapData :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 1).map
          (originalCartierCommonModelToFullComplex C E σ) ≫
        (F).mapShortComplex.map (originalCartierCommonCechH1ScIso C E).hom)
      ((augmentationFiniteHR% cartierFiniteH1Data) σ MI 0)
      ((S).moduleCatLeftHomologyData.map F) := by
  let φ := (shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 1).map
      (originalCartierCommonModelToFullComplex C E σ) ≫
    (F).mapShortComplex.map (originalCartierCommonCechH1ScIso C E).hom
  let h₁ := (augmentationFiniteHR% cartierFiniteH1Data) σ MI 0
  let h₂ := (S).moduleCatLeftHomologyData.map F
  have hi : (F).map (ModuleCat.ofHom (MI).toC.f1) ≫ h₂.i = h₁.i ≫ φ.τ₂ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro t x
    simp only [h₁, h₂, φ, originalCartierCommonModelToFullComplex, originalCartierCommonCechH1ScIso,
      augmentationTotalHR% cartierPrimalFiniteZeroIso,
      augmentationFiniteHR% cartierFiniteH1Data,
      ShortComplex.LeftHomologyData.map_i, HomologicalComplex.extend.leftHomologyData_i,
      commonCechModelToFullZ, commonCechModelToFull,
      HomologicalComplex.extendMap_f, HomologicalComplex.comp_f,
      HomologicalComplex.eqToHom_f, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
      twoTermCochainH1Data, twoTermCochainMap, fullCechTruncationInclusion,
      ShortComplex.moduleCatLeftHomologyData, fullCechShortComplexIso,
      Iso.trans_hom, ShortComplex.comp_τ₂, ShortComplex.isoMk_hom_τ₂]
    simp
  refine { φK := (F).map (ModuleCat.ofHom (MI).toC.f1)
           φH := (F).map (ModuleCat.ofHom (MI).toC.H1map)
           commi := hi
           commf' := ?_
           commπ := ?_ }
  · apply (cancel_mono h₂.i).1
    rw [Category.assoc, hi, ← Category.assoc, h₁.f'_i, Category.assoc, h₂.f'_i]
    exact φ.comm₁₂.symm
  ·
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro t x
    simp only [h₁, h₂, ShortComplex.LeftHomologyData.map_π,
      augmentationFiniteHR% cartierFiniteH1Data,
      HomologicalComplex.extend.leftHomologyData_π, twoTermCochainH1Data,
      ShortComplex.moduleCatLeftHomologyData,
      ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
    rfl

private theorem originalCartierCommonModelToFullComplex_H1
    (x : (B).homology 1) :
    originalCartierCommonCechPointH1 C E σ
      (homologyMap (originalCartierCommonModelToFullComplex C E σ) 1 x) =
    originalCartierFinitePointH1 C₀ I hI MI σ 0 x := by
  have h := (originalCartierCommonModelH1MapData C E σ).homologyMap_comm
  rw [ShortComplex.homologyMap_comp] at h
  have hx := congrArg (fun v => v x) h
  change ((S).moduleCatLeftHomologyData.map F).homologyIso.hom
      (ShortComplex.homologyMap ((F).mapShortComplex.map
        (originalCartierCommonCechH1ScIso C E).hom)
          (homologyMap (originalCartierCommonModelToFullComplex C E σ) 1 x)) =
    (F).map (ModuleCat.ofHom (MI).toC.H1map) (originalCartierDirectFiniteH1 σ MI 0 x) at hx
  change arithmeticPointH1 C₀ σ I hI
      (((commonCechTruncationH1 C₀ I hI).baseChange R ℂ _ _) _) = _
  rw [hx]
  change arithmeticPointH1 C₀ σ I hI
      (((commonCechTruncationH1 C₀ I hI).baseChange R ℂ _ _)
        ((F).map (ModuleCat.ofHom (MI).toC.H1map) (originalCartierDirectFiniteH1 σ MI 0 x))) =
    arithmeticPointH1 C₀ σ I hI
      (((actualCanonicalModelH1 C₀ hI MI).baseChange R ℂ _ _)
        (originalCartierDirectFiniteH1 σ MI 0 x))
  generalize originalCartierDirectFiniteH1 σ MI 0 x = v
  induction v using TensorProduct.induction_on with
  | zero => simp [originalCartierFinitePointH1, actualCanonicalModelH1]
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul t v =>
      simp only [originalCartierFinitePointH1, actualCanonicalModelH1,
        LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul]
      rfl

/-- The same original common augmentation, without changing its input model. -/
abbrev originalCartierCommonArithmeticAugmentation :=
  commonTwistAugmentationCech R C.dimension GI GO f C.dimension_pos

/-- Arbitrary homology, not merely finite images: the inverse actual finite
lift receiver equals BC of the actual augmentation followed by original HR.
This leg contributes no new scalar or shift sign. -/
theorem originalCartierCommonTotalPointH1_augmentation :
    (originalCartierCommonTotalPointH1 C E σ).toLinearMap.comp
      (homologyMap (originalCartierCommonPrimalCoefficientMap C E σ) 1).hom =
    (originalCartierCommonCechPointH1 C E σ).toLinearMap.comp
      (homologyMap ((BC).map (originalCartierCommonArithmeticAugmentation C E)) 1).hom := by
  let l := (z).hom ≫ (BC).map (originalCartierFinitePrimalLift C E)
  haveI : QuasiIso (originalCartierFinitePrimalLift C E) :=
    arithmeticCommonTwistModelLift_quasiIso C I O hI hO u MI
  haveI : QuasiIso l := inferInstanceAs (QuasiIso (_ ≫ _))
  haveI := originalCartierCommonPrimalFiniteComplexMap_H1 C E σ
  have hc : l ≫ originalCartierCommonPrimalCoefficientMap C E σ =
      (augmentationTotalHR% cartierCommonPrimalLift) C E σ := by
    simp only [l, augmentationTotalHR% cartierCommonPrimalLift,
      originalCartierCommonPrimalFiniteComplexMap, Category.assoc]
  have H₀ := (F).mapHomotopy (arithmeticCommonTwistModelLift_homotopy C I O hI hO u MI)
  have HH : Homotopy (l ≫ (BC).map (originalCartierCommonArithmeticAugmentation C E))
      (originalCartierCommonModelToFullComplex C E σ) := by
    simpa only [l, originalCartierFinitePrimalLift,
      originalCartierCommonArithmeticAugmentation, originalCartierCommonModelToFullComplex,
      Functor.map_comp, Category.assoc] using H₀.compLeft (z).hom
  ext x
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap l 1)).1 inferInstance x
  simp only [LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, hc]
  change originalCartierFinitePointH1 C₀ I hI MI σ 0
      ((inv (homologyMap ((augmentationTotalHR% cartierCommonPrimalLift) C E σ) 1))
        (homologyMap ((augmentationTotalHR% cartierCommonPrimalLift) C E σ) 1 v)) = _
  rw [← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply]
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, HH.homologyMap_eq 1]
  exact (originalCartierCommonModelToFullComplex_H1 C E σ v).symm

end ArithCoh.Faltings.RiemannRochConstruction
