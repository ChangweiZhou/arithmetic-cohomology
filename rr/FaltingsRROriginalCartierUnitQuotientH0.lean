import FaltingsRROriginalCartierPrimalPointQuotient
import FaltingsRROriginalPointQuotientEvaluation
import FaltingsOriginalProjectionSquare
import RequestProject.SerreLambda.CommonCechH0Naturality

/-! SOURCE ONLY / UNCOMPILED. The actual original unit total enters the
second summand of its original Cartier cone, and the fixed quotient receiver
is the original restriction on H0. The finite lift is used only through its
own augmentation homotopy. No trace identity, Alpha normalization or final
adjoint theorem is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex Opposite
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "unitQuotientFinite%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitQuotientTotal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierTotalTraceHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitQuotientData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalPointQuotient
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitQuotientPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "unitQuotientProjection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare)
local macro "unitQuotientSectionsApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0DirectKernelCandidate
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_apply)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "MO" => commonCechFiniteModel C₀ O hO
local notation "g" => (insertionSequence E.ι O).g
local notation "Q" => restrictQuot E.ι O
local notation "S" => curveInsertionSheafSequence C₀ E O
local notation "CZ" => serreSheafCechFunctorZ R C.dimension
local notation "SZ" => (S).map CZ
local notation "rR" => originalCartierPrimalTotalArrow C E.ι E.cartier
local notation "CPR" => mappingCone rR
local notation "qR" => originalCartierPrimalInsertionConeQuotientTotal C E
local notation "aug" => s3bAugmentation R C.dimension GO C.dimension_pos
local notation "liftR" => arithmeticS3BModelLift C O hO MO
local instance : (GO).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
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
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_separable C₀ E
local notation "P" => (unitQuotientPoint% originalPointPolyData) C σ
local notation "TP" => (totT ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "rσ" => originalCartierTotalPrimalArrow C E σ
local notation "coef" => originalCartierPrimalConeCoefficients C E σ
local notation "b" => originalCartierUnitPrimalCoefficientMap C E σ
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "iσ" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence iσ (complexLine C₀ σ O)
local notation "B" => (BC).obj (serreTranslatedFiniteModel MO 0)
local notation "z" => (unitQuotientTotal% cartierPrimalFiniteZeroIso) σ MO
local notation "l" => (unitQuotientTotal% cartierUnitPrimalLift) C E σ
local notation "rhoQ" => baseAction (pnBase R C.dimension) (S).X₃
local notation "U" => pnSys R C.dimension
local notation "qData" => (unitQuotientData% cartierPrimalQuotientH0Data) C E σ
local notation "mData" => (unitQuotientFinite% cartierFiniteH0Data) σ MO 0

/-- The identity middle component of the ORIGINAL unit-row iso leaves
precisely the actual S3B augmentation followed by the original restriction. -/
@[reassoc] theorem originalCartierPrimalInsertionConeQuotientTotal_inr :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    mappingCone.inr rR ≫ qR = aug ≫ (SZ).g := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp [originalCartierPrimalInsertionConeQuotientTotal,
    originalCartierPrimalInsertionConeRight,originalCartierPrimalConeRight,
    originalCartierPrimalUnitRowIso,mappingCone.map,Category.assoc]

private def cartierUnitModelQuotientComplex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    B ⟶ (BC).obj (SZ).X₃ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (z).hom ≫ (BC).map (commonCechModelToFullZ C₀ O MO ≫ (SZ).g)

private def cartierUnitModelQuotientCycles :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 (MO).d →ₗ[R] _ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (fullCechTruncationKernelEquiv rhoQ U).toLinearMap.comp
    (((commonCechTruncationMap C₀ g).H0map).comp (MO).toC.H0map)

/-- Read this PARTICULAR model map in the existing kernel homology data.
Its map on H0 is literally the original restriction of (MO).toC.H0map. -/
private def cartierUnitModelQuotientH0Data :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).map
        (cartierUnitModelQuotientComplex C E σ)) mData qData := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f := (shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) 0).map
    (cartierUnitModelQuotientComplex C E σ)
  let u := (F).map (ModuleCat.ofHom (cartierUnitModelQuotientCycles C E))
  have hi : u ≫ (qData).i = (mData).i ≫ f.τ₂ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro a x
    simp only [u,f,cartierUnitModelQuotientComplex,cartierUnitModelQuotientCycles,
      unitQuotientTotal% cartierPrimalFiniteZeroIso,
      unitQuotientData% cartierPrimalQuotientH0Data,
      unitQuotientFinite% cartierFiniteH0Data,
      ShortComplex.LeftHomologyData.map_i,HomologicalComplex.extend.leftHomologyData_i,
      commonCechModelToFullZ,commonCechModelToFull,HomologicalComplex.extendMap_f,
      HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f,
      Functor.map_comp,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
      twoTermCochainH0Data,twoTermCochainMap,fullCechTruncationInclusion,
      fullCechH0Data,fullCechTruncationKernelEquiv,LinearMap.comp_apply,
      serreSheafCechFunctorZ,ShortComplex.moduleCatLeftHomologyData]
    rfl
  refine { φK := u, φH := u, commi := hi, commf' := ?_, commπ := ?_ }
  · apply (cancel_mono (qData).i).1
    rw [Category.assoc,hi,← Category.assoc,(mData).f'_i,Category.assoc,(qData).f'_i]
    exact f.comm₁₂.symm
  · simp only [unitQuotientFinite% cartierFiniteH0Data,
      unitQuotientData% cartierPrimalQuotientH0Data,
      ShortComplex.LeftHomologyData.map_π,HomologicalComplex.extend.leftHomologyData_π,
      twoTermCochainH0Data,fullCechH0Data,Functor.map_id,Category.comp_id,Category.id_comp]

private theorem cartierUnitModelQuotientPointH0 (x : (B).homology 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierPrimalQuotientCechPointH0 C E σ
      (homologyMap (cartierUnitModelQuotientComplex C E σ) 0 x) =
    PointPair.seqG φ S0 0 (originalCartierFinitePointH0 C₀ O hO MO σ 0 x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x)
    (cartierUnitModelQuotientH0Data C E σ).homologyMap_comm
  change (qData).homologyIso.hom
      (homologyMap (cartierUnitModelQuotientComplex C E σ) 0 x) =
    (F).map (ModuleCat.ofHom (cartierUnitModelQuotientCycles C E))
      (originalCartierDirectFiniteH0 σ MO 0 x) at h
  change arithmeticOriginalQuotientH0 C₀ σ E O hO
      (((commonCechTruncationH0 C₀ Q).baseChange R ℂ _ _)
        (((fullCechTruncationKernelEquiv rhoQ U).symm.baseChange R ℂ _ _) _)) = _
  rw [h]
  have hp := LinearMap.congr_fun (unitQuotientProjection% C₀ σ E O hO)
    (((actualCanonicalModelH0 C₀ MO).baseChange R ℂ _ _)
      (originalCartierDirectFiniteH0 σ MO 0 x))
  rw [show PointPair.seqG φ S0 0
      (originalCartierFinitePointH0 C₀ O hO MO σ 0 x) =
    arithmeticOriginalQuotientH0 C₀ σ E O hO
      (((originalImageRestriction C₀ E O).baseChange ℂ)
        (((actualCanonicalModelH0 C₀ MO).baseChange R ℂ _ _)
          (originalCartierDirectFiniteH0 σ MO 0 x))) from hp]
  congr 1
  generalize originalCartierDirectFiniteH0 σ MO 0 x = v
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simpa only [map_add] using congrArg₂ (·+·) hv hw
  | tmul a v =>
      simp only [ModuleCat.ExtendScalars.map_tmul,LinearEquiv.baseChange_tmul,
        LinearMap.baseChange_tmul,cartierUnitModelQuotientCycles,LinearMap.comp_apply,
        LinearEquiv.symm_apply_apply]
      apply congrArg (fun t => a ⊗ₜ[R] t)
      exact commonCechTruncationH0_naturality C₀ g ((MO).toC.H0map v)

/-- The full actual unit total map, not only its finite-image restriction.
Coverage is by its already fixed finite-lift homology equivalence. -/
theorem originalCartierPrimalConeQuotientPointH0_inr (Y : (TP).homology 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierPrimalConeQuotientPointH0 C E σ
      (homologyMap (mappingCone.inr rσ) 0 Y) =
    PointPair.seqG φ S0 0 (originalCartierUnitTotalPointH0 C E σ Y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierUnitPrimalFiniteComplexMap_H0 C E σ
  letI := originalCartierPrimalConeCoefficients_homologyMap_isIso C E σ
  letI := originalCartierPrimalInsertionConeQuotientTotal_quasiIso C E
  letI : QuasiIso ((BC).map qR) := inferInstance
  have hl : l = (z).hom ≫ (BC).map liftR ≫ b := rfl
  have hi : l ≫ mappingCone.inr rσ =
      ((z).hom ≫ (BC).map liftR ≫ (BC).map (mappingCone.inr rR)) ≫ coef := by
    rw [hl,Category.assoc,Category.assoc,← originalCartierPrimalConeCoefficients_inr]
    simp only [Category.assoc]
  have hq : (BC).map (mappingCone.inr rR) ≫ (BC).map qR =
      (BC).map aug ≫ (BC).map (SZ).g := by
    rw [← Functor.map_comp,originalCartierPrimalInsertionConeQuotientTotal_inr,
      Functor.map_comp]
  have H := (F).mapHomotopy
    ((arithmeticS3BModelLift_homotopy C O hO MO).compRight (SZ).g)
  have HH : Homotopy
      (((z).hom ≫ (BC).map liftR ≫ (BC).map (mappingCone.inr rR)) ≫ (BC).map qR)
      (cartierUnitModelQuotientComplex C E σ) := by
    rw [Category.assoc,Category.assoc,hq]
    simpa only [cartierUnitModelQuotientComplex,Functor.map_comp,Category.assoc]
      using H.compLeft (z).hom
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap l 0)).1 inferInstance Y
  have hu : originalCartierUnitTotalPointH0 C E σ (homologyMap l 0 x) =
      originalCartierFinitePointH0 C₀ O hO MO σ 0 x := by
    change originalCartierFinitePointH0 C₀ O hO MO σ 0
      (inv (homologyMap l 0) (homologyMap l 0 x)) = _
    rw [← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply]
  rw [hu,← ModuleCat.comp_apply,← homologyMap_comp,hi,homologyMap_comp]
  change originalCartierPrimalQuotientCechPointH0 C E σ
    (homologyMap ((BC).map qR) 0
      (inv (homologyMap coef 0)
        (homologyMap coef 0
          (homologyMap ((z).hom ≫ (BC).map liftR ≫ (BC).map (mappingCone.inr rR)) 0 x)))) = _
  rw [← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply,
    ← ModuleCat.comp_apply,← homologyMap_comp,HH.homologyMap_eq 0]
  exact cartierUnitModelQuotientPointH0 C E σ x


/-- The ORIGINAL supported scalar section of the literal global unit is
one. This is just the original quotient H0/sections readback followed by
both original pullback-unit maps, not point or trace normalization. -/
theorem originalAdjunctionSupportScalarSection_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionSupportScalarSection C E σ
      (PointPair.seqG φ S0 0 (originalAdjunctionPointUnitH0 C σ)) = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let jσ := complexFibreι C₀ σ
  unfold originalAdjunctionSupportScalarSection
  rw [unitQuotientSectionsApply%]
  change (pullbackUnitIso' iσ).hom.app ⊤
    (((Scheme.Modules.pullback iσ).map (pullbackUnitIso' jσ).hom).app ⊤
      (H0AddEquiv (modAb (S0).X₃) ⊤
        (H'map ((moduleSheafToAb (complexFibre C₀ σ)).map (S0).g) 0 ⊤
          (originalAdjunctionPointUnitH0 C σ)))) = 1
  rw [H'map_apply,H0AddEquiv_comp_mk₀]
  unfold originalAdjunctionPointUnitH0
  rw [AddEquiv.apply_symm_apply]
  change (pullbackUnitIso iσ).hom.app ⊤
    (((Scheme.Modules.pullback iσ).map (pullbackUnitIso jσ).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app
        (complexLine C₀ σ O)).app ⊤
          ((pullbackUnitIso jσ).inv.app ⊤ (1 : Γ(complexFibre C₀ σ,⊤))))) = 1
  rw [pullbackMap_unit_top]
  have hu : (pullbackUnitIso jσ).hom.app ⊤
      ((pullbackUnitIso jσ).inv.app ⊤ (1 : Γ(complexFibre C₀ σ,⊤))) = 1 := by
    exact ConcreteCategory.congr_hom
      (congrArg (fun f => f.app ⊤) (pullbackUnitIso jσ).inv_hom_id) 1
  rw [hu,pullbackUnitIso_unit_top]
  exact map_one _

/-- Point values of the SAME restricted unit, with no Alpha or trace input. -/
theorem originalAdjunctionSupportUnit_evaluation
    (j : primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (PointPair.seqG φ S0 0 (originalAdjunctionPointUnitH0 C σ)) j = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalAdjunctionSupportScalarSection_point,
    originalAdjunctionSupportScalarSection_unit,map_one,map_one]

/-- The requested unit cone class is the preimage of the already fixed
global unit under the EXISTING total H0 equivalence. Its supported value is
one by the proven inr square, not by its definition. -/
theorem originalCartierPrimalConeQuotientPointH0_inr_unit_evaluation
    (j : primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (originalCartierPrimalConeQuotientPointH0 C E σ
        (homologyMap (mappingCone.inr rσ) 0
          ((originalCartierUnitTotalPointH0 C E σ).symm
            (originalAdjunctionPointUnitH0 C σ)))) j = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierPrimalConeQuotientPointH0_inr,
    LinearEquiv.apply_symm_apply,originalAdjunctionSupportUnit_evaluation]

end ArithCoh.Faltings.RiemannRochConstruction
