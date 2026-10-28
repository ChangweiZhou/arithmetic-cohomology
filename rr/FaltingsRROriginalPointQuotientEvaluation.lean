import FaltingsRROriginalCartierPrimalPointQuotient
import FaltingsRROriginalPointCechAugmentation
import FaltingsRRActualPointConeAugmentation
import FaltingsRRActualAdjunctionSupportedProductEvaluation
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology

/-! SOURCE ONLY / UNCOMPILED. The original supported unit evaluation on
actual scalar-extended Cartier cone cycles. All unit maps, the original
QH0 base-change map, and the actual arithmetic augmentation are retained.
The evaluation is not defined by the Laurent trace or by the desired equality. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex Opposite
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SheafCoh
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "pointQuotientSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0DirectKernelCandidate
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_apply)
local macro "pointQuotientCone%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalCoefficientCone
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointQuotientData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "pointQuotientSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointQuotientCoeff%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointQuotientCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "Q" => restrictQuot E.ι O
local notation "Dσ" => arithmeticComplexSupport C₀ σ E
local notation "iσ" => arithmeticComplexSupportInclusion C₀ σ E
local notation "fσ" => arithmeticComplexSupportFirst C₀ σ E
local notation "jσ" => complexFibreι C₀ σ
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))

/-- The actual arithmetic supported section, evaluated by the original
support component. Its source is PB_E O_X, not a silently replaced O_E. -/
def originalCartierArithmeticSupportedScalar (k : J)
    (a : HR (baseHom C.f) Q 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (((actualRRRestrictionSupportPoint C₀ E σ k) ≫ fσ).appTop
      ((pullbackUnitIso E.ι).hom.app ⊤ (H0AddEquiv (modAb Q) ⊤ a)))

private theorem originalCartierSupportCoefficient_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (arithmeticComplexSupportCoefficientIso C₀ σ E O).hom ≫
        (Scheme.Modules.pullback iσ).map (pullbackUnitIso jσ).hom ≫
        (pullbackUnitIso iσ).hom =
      (Scheme.Modules.pullback fσ).map (pullbackUnitIso E.ι).hom ≫
        (pullbackUnitIso fσ).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (Scheme.Modules.pullbackComp fσ E.ι).hom.app O ≫
      (Scheme.Modules.pullbackCongr
        (arithmeticComplexSupportInclusion_first C₀ σ E).symm).hom.app O ≫
      (Scheme.Modules.pullbackComp iσ jσ).inv.app O ≫
      (Scheme.Modules.pullback iσ).map (pullbackUnitIso jσ).hom ≫
      (pullbackUnitIso iσ).hom = _
  rw [Category.assoc, Category.assoc, pullbackUnitIso_comp_inv,
    pullbackUnitIso_congr, pullbackUnitIso_comp]

/-- Pure tensors in the ORIGINAL quotient H0 map are evaluated by the
actual original point scalar. This retains both canonical pullback units. -/
theorem originalCartierQuotientPointEvaluation_tmul (k : J) (z : ℂ)
    (a : HR (baseHom C.f) Q 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (arithmeticOriginalQuotientH0 C₀ σ E O hO (z ⊗ₜ[R] a)) k =
      z * originalCartierArithmeticSupportedScalar C E σ k a := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalAdjunctionSupportScalarSection_point]
  unfold originalAdjunctionSupportScalarSection
  rw [pointQuotientSections%, arithmeticOriginalQuotientH0_tmul]
  let t := H0AddEquiv (modAb Q) ⊤ a
  let η := (Scheme.Modules.pullbackPushforwardAdjunction fσ).unit.app
    ((Scheme.Modules.pullback E.ι).obj O)
  let r := actualRRRestrictionSupportPoint C₀ E σ k
  have hu := congrArg (fun u => u.app ⊤ (η.app ⊤ t))
    (originalCartierSupportCoefficient_unit C E σ)
  simp only [modules_comp_app, Function.comp_apply] at hu
  simp only [Scheme.Modules.Hom.app_smul]
  rw [hu, pullbackMap_unit_top, pullbackUnitIso_unit_top]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (r.appTop (baseHom (arithmeticComplexSupportMap C₀ σ E) z *
      (fσ).appTop ((pullbackUnitIso E.ι).hom.app ⊤ t))) = _
  rw [map_mul, map_mul]
  have hr : r ≫ arithmeticComplexSupportMap C₀ σ E = 𝟙 _ := by
    calc
      _ = (r ≫ iσ) ≫ complexFibreMap C₀ σ := by
        rw [Category.assoc, arithmeticComplexSupportInclusion_map]
      _ = (primeHorizontalOriginalPoint C₀ E σ k).val ≫ complexFibreMap C₀ σ := by
        rw [show r ≫ iσ = (primeHorizontalOriginalPoint C₀ E σ k).val from
          primeHorizontalActualSupport_component C₀ E σ k]
      _ = 𝟙 _ := (primeHorizontalOriginalPoint C₀ E σ k).comm
  have hz : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (r.appTop (baseHom (arithmeticComplexSupportMap C₀ σ E) z)) = z := by
    rw [← baseHom_comp, hr]
    simp [baseHom]
  rw [hz]
  rfl

/-! The coefficient cone is degreewise invertible. Flat scalar extension
preserves its ORIGINAL arithmetic cycle kernel. Thus every literal complex
cycle, not merely every homology class modulo boundaries, is covered. -/
local notation "rR" => originalCartierPrimalTotalArrow C E.ι E.cartier
local notation "CPR" => mappingCone rR
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "Z" => LinearMap.ker ((CPR).d 0 1).hom
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "coef" => originalCartierPrimalConeCoefficients C E σ
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

private def originalCartierPrimalCoefficientDegree (n : ℤ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj CPR).X n ≅ (CP).X n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  mappingCone.mapHomologicalComplexXIso rR F n ≪≫
    (pointQuotientCone% originalCartierPrimalCoefficientConeDegreeIso) C E σ n

/-- Exact cycle coverage of the fixed coefficient map, using its literal
component inverse and the scalar-extended ORIGINAL kernel inclusion. -/
theorem originalCartierPrimalTensorCycle_surjective_on_cycles
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ t : ℂ ⊗[R] Z, originalCartierPrimalTensorCycle C E σ t = x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := originalCartierPrimalCoefficientDegree C E σ 0
  let y := e.inv x
  have hy : ((BC).obj CPR).d 0 1 y = 0 := by
    apply (originalCartierPrimalCoefficientDegree C E σ 1).toLinearEquiv.injective
    change (coef).f 1 (((BC).obj CPR).d 0 1 y) = (coef).f 1 0
    rw [map_zero, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm,
      ModuleCat.comp_apply]
    change (CP).d 0 1 (e.hom (e.inv x)) = 0
    simpa only [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] using hx
  let h := ((CPR).sc 0).moduleCatLeftHomologyData.map F
  let v : ModuleCat.of ℂ ℂ ⟶ ((BC).obj CPR).X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ y)
  have hv : v ≫ ((BC).obj CPR).d 0 1 = 0 := by
    ext c
    change ((BC).obj CPR).d 0 1 (c • y) = 0
    rw [map_smul, hy, smul_zero]
  let t : ℂ ⊗[R] Z := h.liftK v hv 1
  refine ⟨t, ?_⟩
  have ht := congrArg (fun u => u (1 : ℂ)) (h.liftK_i v hv)
  have ht' : h.i t = y := by
    simpa only [ModuleCat.comp_apply, v, LinearMap.toSpanSingleton_apply,
      one_smul] using ht
  change e.hom (h.i t) = x
  rw [ht']
  exact ConcreteCategory.congr_hom e.inv_hom_id x

open ArithCoh.Faltings.RRPointOriginalApplication

/-- Restrict the SAME arithmetic supported H0 section to the original
containing chart, then evaluate its actual quotient/unit map at the point. -/
private theorem originalCartierArithmeticSupportedScalar_singleton (k : J) (x : Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierArithmeticSupportedScalar C E σ k
      (originalCartierPrimalCycleArithmeticH0 C E x) =
    (pointQuotientData% originalPointScalar) C E σ k
      (show Γ(C.X, C.embedding ⁻¹ᵁ standardOpen R C.dimension
          ((pointQuotientData% originalPointChart) C E σ k)) from by
        simpa only [stdInter, Finset.inf_singleton] using
          ((pointQuotientSmart% cartierPrimalB) C E x).val
            {(pointQuotientData% originalPointChart) C E σ k}) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let i := (pointQuotientData% originalPointChart) C E σ k
  let V := C.embedding ⁻¹ᵁ stdInter R C.dimension {i}
  let r := actualRRRestrictionSupportPoint C₀ E σ k
  let g := r ≫ fσ
  let q := (primeHorizontalOriginalPoint C₀ E σ k).val ≫ jσ
  have hg : g ≫ E.ι = q := by
    change (r ≫ fσ) ≫ E.ι = _
    rw [Category.assoc, ← arithmeticComplexSupportInclusion_first,
      ← Category.assoc, primeHorizontalActualSupport_component]
  have hq : ⊤ ≤ q ⁻¹ᵁ V := by
    simpa only [q,V,stdInter,Finset.inf_singleton] using
      (pointQuotientData% originalPointArithmetic_mem) C E σ k
  have hgv : ⊤ ≤ g ⁻¹ᵁ (E.ι ⁻¹ᵁ V) := by
    simpa only [← Scheme.Hom.comp_preimage,hg] using hq
  let a := H0AddEquiv (modAb Q) ⊤ (originalCartierPrimalCycleArithmeticH0 C E x)
  let b := ((pointQuotientSmart% cartierPrimalB) C E x).val {i}
  have hs := originalCartierPrimalArithmeticH0_singleton C E x i
  change (Q).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a =
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app O).app V b at hs
  have hu := congrArg (fun m => m.app V b) (unit_app_unit_comp E.ι)
  have hn := (pullbackUnitIso E.ι).hom.naturality
    (homOfLE (show E.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op
  have hv : E.D.presheaf.map (homOfLE (show E.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op
      ((pullbackUnitIso E.ι).hom.app ⊤ a) = E.ι.app V b := by
    rw [← ConcreteCategory.comp_apply, ← hn, ConcreteCategory.comp_apply,hs]
    exact hu
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (g.appTop ((pullbackUnitIso E.ι).hom.app ⊤ a)) = _
  have hres : E.D.presheaf.map
      (homOfLE (show E.ι ⁻¹ᵁ V ≤ ⊤ from le_top)).op ≫
      g.appLE (E.ι ⁻¹ᵁ V) ⊤ hgv = g.appTop := by
    dsimp only [Scheme.Hom.appLE]
    rw [g.naturality_assoc, ← Functor.map_comp]
    simp
  change _ = ((canonicalSectionScalarMap q V hq).hom b)
  rw [← hres, CommRingCat.comp_apply, hv]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (g.appLE (E.ι ⁻¹ᵁ V) ⊤ hgv (E.ι.app V b)) = _
  simpa only [canonicalSectionScalarMap,Scheme.Hom.comp_appLE,
    CommRingCat.hom_comp,RingHom.comp_apply,hg] using rfl

/-- The actual coefficient-cone map preserves its right projection on every
pure tensor. This is the native additive-functor cone iso, not a new lift. -/
private theorem originalCartierTensorCycle_snd_tmul (z : ℂ) (x : Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (mappingCone.snd (originalCartierTotalPrimalArrow C E σ)).v 0 0 (by omega)
      (originalCartierPrimalTensorCycle C E σ (z ⊗ₜ[R] x)) =
    z • (pointQuotientCoeff% cartierCoefficientTerm) (S := ℂ)
      (s3bPolyData R C.dimension (arithmeticSerrePushforward C₀ O hO) C.dimension_pos) 0
      ((mappingCone.snd rR).v 0 0 (by omega) x.val) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalCartierPrimalTensorCycle originalCartierPrimalConeCoefficients
    originalCartierPrimalCoefficientConeMap
  simp only [LinearMap.comp_apply,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul,ShortComplex.moduleCatLeftHomologyData,
    mappingCone.mapHomologicalComplexIso,mappingCone.mapHomologicalComplexXIso,
    mappingCone.mapHomologicalComplexXIso'_hom,mappingCone.map,mappingCone.desc_f,
    HomComplex.Cochain.comp_zero_cochain_v,HomComplex.Cochain.ofHom_v,
    ModuleCat.add_apply,ModuleCat.comp_apply,map_add,map_smul,
    mappingCone.inl_v_snd_v,mappingCone.inr_f_snd_v,
    mappingCone.inl_v_fst_v,mappingCone.inr_f_fst_v,
    ModuleCat.id_apply,ModuleCat.zero_apply,zero_add,add_zero,smul_zero,
    originalCartierUnitPrimalCoefficientMap,
    pointQuotientCoverage% cartierPrimalCoefficientMap,
    pointQuotientCoverage% cartierCoefficientDegreeMap,
    pointQuotientCoeff% cartierExtendFinite_tmul]

/-- Pure-tensor readback at the actual original point. The last equality
uses the original resolutionπ and original Xi-chart alpha coefficients. -/
private theorem originalCartierTensorCycle_evaluation_tmul (k : J) (z : ℂ) (x : Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (originalCartierPrimalTensorCyclesPointH0 C E σ (z ⊗ₜ[R] x)) k =
    originalPointConeAugmentation C E σ k
      (originalCartierPrimalTensorCycle C E σ (z ⊗ₜ[R] x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
    (arithmeticOriginalQuotientH0 C₀ σ E O hO
      (z ⊗ₜ[R] originalCartierPrimalCycleArithmeticH0 C E x)) k = _
  rw [originalCartierQuotientPointEvaluation_tmul,
    originalCartierArithmeticSupportedScalar_singleton,originalCartierPrimalB_s3b,
    originalPointS3BAugmentation_singleton, originalPointConeAugmentation_alpha,
    originalCartierTensorCycle_snd_tmul]
  simp only [originalPointPrimalSingletonValue_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Evaluation on every scalar-extended original arithmetic cycle. -/
theorem originalCartierTensorCycles_pointEvaluation (k : J) (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (originalCartierPrimalTensorCyclesPointH0 C E σ t) k =
    originalPointConeAugmentation C E σ k (originalCartierPrimalTensorCycle C E σ t) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, LinearEquiv.map_zero, Pi.zero_apply]
    have hz := originalPointConeAugmentation_smul C E σ k 0 (0 : (CP).X 0)
    simpa only [zero_smul, zero_mul] using hz.symm
  | add t u ht hu =>
    simpa only [map_add,LinearEquiv.map_add,Pi.add_apply,
      originalPointConeAugmentation_add,ht,hu]
  | tmul z x => exact originalCartierTensorCycle_evaluation_tmul C E σ k z x

/-- TERMINAL ORIGINAL UNIT QUOTIENT READBACK. Every literal closed cone
input is covered by the SAME scalar-extended arithmetic cycle kernel.
No replacement pairing, point scalar, boundary representative, or equality
hypothesis is supplied. -/
theorem originalCartierPrimalConeQuotientPointH0_evaluation (k : J)
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
      (originalCartierPrimalConeQuotientPointH0 C E σ
        (originalCartierTotalCycleClass CP 0 x hx)) k =
      originalPointConeAugmentation C E σ k x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t, rfl⟩ := originalCartierPrimalTensorCycle_surjective_on_cycles C E σ x hx
  rw [originalCartierPrimalConeQuotientPointH0_tensor]
  exact originalCartierTensorCycles_pointEvaluation C E σ k t

end ArithCoh.Faltings.RiemannRochConstruction
