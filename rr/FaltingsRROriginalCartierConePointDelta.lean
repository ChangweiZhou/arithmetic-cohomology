import FaltingsRROriginalCartierPrimalPointQuotient
import FaltingsRROriginalCartierCommonH1Augmentation
import FaltingsRROriginalCommonCechH1Naturality
import FaltingsRRActualHaarChiIsoTransport

/-! SOURCE ONLY / UNCOMPILED. The final primal leg: the same normalized
Cartier cone pairing reads the ORIGINAL seqδ under the original scalar
kernel coordinate. All original cone classes are covered, and boundaries
are removed only by the already proved chain pairing. No final point trace
or SecondTraceRow is imported, so this is a non-circular lower receiver. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex HomComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct nonZeroDivisors
local macro "pointDeltaSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointDeltaAug%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCommonH1Augmentation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointDeltaPair%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointDeltaCycles%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConeHomologyPairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointDeltaHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointDeltaLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCycleLift
    `ArithCoh.Faltings.RiemannRochConstruction.cartierCochainCycleLift)
local macro "pointDeltaData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "A" => twistDown E.ι O
local notation "hA" => locallyRankOne_twistDown E.ι O E.cartier hO
local notation "aI" => twistDownUnitIso E.ι
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "rR" => originalCartierPrimalTotalArrow C E.ι E.cartier
local notation "CPR" => mappingCone rR
local notation "TR" => arithmeticCommonTwistTotal C I O E.cartier hO (immersionIdealInclusion E.ι)
local notation "Z" => LinearMap.ker ((CPR).d 0 1).hom
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "rσ" => (pointDeltaData% originalPointCommonRightPolyHom) C E σ
local notation "Qσ" => (pointDeltaData% originalPointCommonPolyData) C E σ
local notation "Tσ" => (totT ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).complex
local notation "Gσ" => (totG ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).complex
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "coef" => originalCartierPrimalConeCoefficients C E σ
local notation "aσ" => originalCartierCommonPrimalCoefficientMap C E σ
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
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence ι (complexLine C₀ σ O)
local notation "κ" => arithmeticOriginalKernelSheafMap C₀ σ E O
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (complexLine C₀ σ O)) :=
  closedImmersion_unit_epi ι _ (complexLine_locallyRankOne C₀ σ O hO)
local notation "hs0" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (complexLine C₀ σ O))
local notation "ρI" => baseAction (pnBase R C.dimension) GI
local notation "U" => pnSys R C.dimension
local notation "SC" => fullCechShortComplex ρI U 0
local notation "aug" => originalCartierCommonArithmeticAugmentation C E

private def cartierArithmeticConeBoundary :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Z →ₗ[R] (TR).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (-(mappingCone.fst rR).1.v 0 1 rfl).hom.comp (LinearMap.ker ((CPR).d 0 1).hom).subtype

private theorem cartierArithmeticConeBoundary_closed (x : Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TR).d 1 2 (cartierArithmeticConeBoundary C E x) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x.val) (mappingCone.d_fst_v rR 0 1 2 rfl rfl)
  simp only [ModuleCat.comp_apply,x.property,map_zero,ModuleCat.neg_apply] at h
  simpa only [cartierArithmeticConeBoundary,LinearMap.comp_apply,ModuleCat.neg_apply,map_neg] using h.symm

private def cartierArithmeticBoundaryCech :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Z →ₗ[R] (SC).moduleCatLeftHomologyData.K :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (commonCechTruncationMap C₀ (aI).hom).f1.comp (originalCartierPrimalConeKernelSmart C E)

/-- Component calculation of the ORIGINAL augmented cone. The unit-row
inverse in cartierPrimalA cancels its own canonical forward map. -/
private theorem cartierArithmeticBoundaryCech_i (x : Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (SC).moduleCatLeftHomologyData.i (cartierArithmeticBoundaryCech C E x) =
    ((pointDeltaAug% originalCartierCommonCechH1ScIso) C E).hom.τ₂
      ((aug).f 1 (cartierArithmeticConeBoundary C E x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change moduleCechLinearMap ((Scheme.Modules.pushforward C.embedding).map (aI).hom) 1
    ((pointDeltaSmart% cartierPrimalA) C E x) = _
  unfold cartierArithmeticConeBoundary
  simp only [LinearMap.comp_apply,ModuleCat.neg_apply]
  simp only [pointDeltaSmart% cartierPrimalA, pointDeltaSmart% cartierPrimalImage]
  simp only [originalCartierPrimalInsertionConeRight,originalCartierPrimalConeRight,
    HomologicalComplex.comp_f,ModuleCat.comp_apply,mappingCone.map,
    mappingCone.desc_f,Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
    mappingCone.inl_v_fst_v_assoc,mappingCone.inr_f_fst_v_assoc,
    Category.comp_id,Category.id_comp,comp_zero,zero_comp,
    zero_add,add_zero,map_neg]
  rw [← ModuleCat.comp_apply,← (pointDeltaSmart% cartierPNCoordinate_map) C
    ((Scheme.Modules.pushforward C.embedding).map (aI).hom) 1]
  simp only [originalCartierPrimalUnitRowIso,Functor.mapIso_inv,
    ShortComplex.isoMk_inv_τ₁,← Functor.map_comp,Category.assoc,
    Iso.inv_hom_id,Functor.map_id,Category.comp_id,
    pointDeltaSmart% cartierPNCoordinate,
    pointDeltaAug% originalCartierCommonCechH1ScIso,fullCechShortComplexIso]
  rfl

private def cartierArithmeticBoundaryComplex (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj TR).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierArithmeticConeBoundary C E).baseChange ℂ t
private theorem cartierArithmeticBoundaryComplex_closed (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj TR).d 1 2 (cartierArithmeticBoundaryComplex C E σ t) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction t using TensorProduct.induction_on with
  | zero => simp [cartierArithmeticBoundaryComplex]
  | add x y hx hy => simpa only [cartierArithmeticBoundaryComplex,map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierArithmeticBoundaryComplex,LinearMap.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul,cartierArithmeticConeBoundary_closed,TensorProduct.tmul_zero]

/-- The actual coefficient-cone comparison preserves minus-first, including
the additive functor's shift comparison. This is a component identity. -/
private theorem cartierTensorCycle_boundary (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalPrimalBoundary C E σ (originalCartierPrimalTensorCycle C E σ t) =
      (aσ).f 1 (cartierArithmeticBoundaryComplex C E σ t) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction t using TensorProduct.induction_on with
  | zero => simp [originalCartierPrimalTensorCycle,cartierArithmeticBoundaryComplex,
      originalCartierTotalPrimalBoundary,pointDeltaPair% cartierConeBoundary_eq]
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [originalCartierPrimalTensorCycle,cartierArithmeticBoundaryComplex,
        cartierArithmeticConeBoundary,LinearMap.comp_apply,LinearMap.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul,originalCartierTotalPrimalBoundary,
        pointDeltaPair% cartierConeBoundary_eq,originalCartierPrimalConeCoefficients,
        originalCartierPrimalCoefficientConeMap,HomologicalComplex.comp_f,
        ModuleCat.comp_apply,mappingCone.mapHomologicalComplexIso,
        mappingCone.mapHomologicalComplexXIso,mappingCone.mapHomologicalComplexXIso',
        mappingCone.map,mappingCone.desc_f,Preadditive.add_comp,Preadditive.comp_add,
        Category.assoc,mappingCone.inl_v_fst_v_assoc,mappingCone.inr_f_fst_v_assoc,
        Category.comp_id,comp_zero,zero_comp,zero_add,add_zero,
        ModuleCat.add_apply,ModuleCat.comp_apply,map_neg]
      rfl

/-- Exact cycle-class readback through the already fixed Cech short-complex
coordinate. This uses its original quotient projection and no new H1 map. -/
private theorem cartierCechH1Class_data
    (x : ((BC).obj (serreSheafCechFunctorZ R C.dimension).obj GI).X 1)
    (hx : ((BC).obj (serreSheafCechFunctorZ R C.dimension).obj GI).d 1 2 x = 0)
    (v : ((SC).moduleCatLeftHomologyData.map F).K)
    (hi : ((F).map ((pointDeltaAug% originalCartierCommonCechH1ScIso) C E).hom.τ₂) x =
      ((SC).moduleCatLeftHomologyData.map F).i v) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((SC).moduleCatLeftHomologyData.map F).homologyIso.hom
      (ShortComplex.homologyMap
        ((F).mapShortComplex.map ((pointDeltaAug% originalCartierCommonCechH1ScIso) C E).hom)
        (originalCartierTotalCycleClass
          ((BC).obj (serreSheafCechFunctorZ R C.dimension).obj GI) 1 x hx)) =
      ((SC).moduleCatLeftHomologyData.map F).π v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A₁ := ((BC).obj (serreSheafCechFunctorZ R C.dimension).obj GI).sc 1
  let f₁ := (F).mapShortComplex.map
    ((pointDeltaAug% originalCartierCommonCechH1ScIso) C E).hom
  let h := (SC).moduleCatLeftHomologyData.map F
  change h.homologyIso.hom (ShortComplex.homologyMap f₁
    (A₁.homologyπ (A₁.moduleCatCyclesIso.inv ⟨x,hx⟩))) = h.π v
  rw [← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,
    ModuleCat.comp_apply,← ModuleCat.comp_apply,
    h.homologyπ_comp_homologyIso_hom,ModuleCat.comp_apply]
  apply congrArg h.π
  apply (ModuleCat.mono_iff_injective h.i).1 inferInstance
  rw [← ModuleCat.comp_apply,h.cyclesIso_hom_comp_i,
    ← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,
    ModuleCat.comp_apply,← ModuleCat.comp_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles,ModuleCat.comp_apply]
  exact hi

private theorem cartierCommonCechPointH1_boundary (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCommonCechPointH1 C E σ
      (originalCartierTotalCycleClass ((BC).obj (serreSheafCechFunctorZ R C.dimension).obj GI) 1
        (((BC).map aug).f 1 (cartierArithmeticBoundaryComplex C E σ t))
        (by rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,
          ModuleCat.comp_apply,cartierArithmeticBoundaryComplex_closed,map_zero])) =
      originalCartierPrimalTensorCyclesIdealH1 C E σ t := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : ((F).map ((pointDeltaAug% originalCartierCommonCechH1ScIso) C E).hom.τ₂)
      (((BC).map aug).f 1 (cartierArithmeticBoundaryComplex C E σ t)) =
      ((SC).moduleCatLeftHomologyData.map F).i
        ((cartierArithmeticBoundaryCech C E).baseChange ℂ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [cartierArithmeticBoundaryComplex]
    | add x y hx hy => simpa only [cartierArithmeticBoundaryComplex,map_add] using congrArg₂ (·+·) hx hy
    | tmul z x =>
      simp only [cartierArithmeticBoundaryComplex,LinearMap.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul,ShortComplex.LeftHomologyData.map_i]
      exact congrArg (fun a => z ⊗ₜ[R] a) (cartierArithmeticBoundaryCech_i C E x).symm
  unfold originalCartierCommonCechPointH1
  simp only [LinearEquiv.trans_apply,CategoryTheory.Iso.toLinearEquiv_apply]
  rw [cartierCechH1Class_data C E σ _ _ _ hi]
  simp only [ShortComplex.LeftHomologyData.map_π]
  have hn := actualIsoPointH1_naturality C₀ A I hA E.cartier (aI).hom σ
  change _ = cohomologyLinearMap φ ((PB).map (aI).hom) 1
    (arithmeticPointH1 C₀ σ A hA
      ((originalCartierPrimalCycleArithmeticH1 C E).baseChange ℂ t))
  rw [← LinearMap.congr_fun hn]
  apply congrArg (arithmeticPointH1 C₀ σ I E.cartier)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul,cartierArithmeticBoundaryCech,
        LinearMap.comp_apply,originalCartierPrimalCycleArithmeticH1]
      exact congrArg (fun a => z ⊗ₜ[R] a)
        (commonCechTruncationH1_naturality C₀ (aI).hom hA E.cartier
          (Submodule.Quotient.mk (originalCartierPrimalConeKernelSmart C E x)))

/-- The original finite-model trace coordinate and the augmented-cone
boundary are the SAME HR class on every scalar-extended original cycle. -/
theorem originalCartierPrimalTensorCycle_boundaryPointH1 (t : ℂ ⊗[R] Z) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierPrimalConeBoundaryPointH1 C E σ
      (originalCartierPrimalTensorCycle C E σ t)
      (originalCartierPrimalTensorCycle_closed C E σ t) =
      originalCartierPrimalTensorCyclesIdealH1 C E σ t := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalCartierPrimalConeBoundaryPointH1
  rw [cartierTensorCycle_boundary,← originalCartierTotalCycleClass_map]
  rw [LinearMap.congr_fun (originalCartierCommonTotalPointH1_augmentation C E σ)]
  rw [originalCartierTotalCycleClass_map]
  exact cartierCommonCechPointH1_boundary C E σ t

/-- Every literal complex cone class has a scalar-extended original cycle
representative modulo an ACTUAL cone boundary. -/
theorem originalCartierPrimalTensorCycle_coverage (x : (CP).X 0)
    (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ t : ℂ ⊗[R] Z, ∃ b : (CP).X (-1),
      originalCartierPrimalTensorCycle C E σ t + (CP).d (-1) 0 b = x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierPrimalConeCoefficients_H0 C E σ
  obtain ⟨v,hv,b,hb⟩ := pointDeltaLift% coef 0 x hx
  let t := (originalFiniteH0BaseChange (F := ℂ) ((CPR).d 0 1).hom).symm ⟨v,hv⟩
  refine ⟨t,b,?_⟩
  have ht : ((F).map ((CPR).sc 0).moduleCatLeftHomologyData.i) t = v := by
    change ((originalFiniteH0BaseChange (F := ℂ) ((CPR).d 0 1).hom) t).val = v
    rw [LinearEquiv.apply_symm_apply]
  simpa only [originalCartierPrimalTensorCycle,LinearMap.comp_apply,ht] using hb

/-- The concrete ideal-to-insertion-kernel cohomology map; this is precisely
originalAdjunctionIdealPointKernel1 after its actual prime specialization. -/
def originalCartierIdealPointKernel1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    HR φ (complexLine C₀ σ I) 1 ≃ₗ[ℂ] HR φ (S0).X₁ 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cohomologyEquiv φ ((PB).mapIso (originalAdjunctionScalarKernelIso C E hO).symm) 1).trans
    (LinearEquiv.ofBijective (cohomologyLinearMap φ κ 1)
      (arithmeticOriginalKernelCohomology_bijective C₀ σ E O hO).2)

/-- SECOND cone adjoint on ALL original complex cycles, now with the
literal original seqδ and the actual supported quotient coordinate. -/
theorem originalCartierCone_originalPoint_seqDelta
    (y : (Gσ).X c) (hy : (Gσ).d c (c+1) y = 0)
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ
      ((mappingCone.inr (originalCartierTotalDualArrow C E σ)).f (n-1)
        (by simpa only [show n-1=c by have h := C.codimension_add_one; omega] using y)) x =
    originalPointSerrePairing1 C I E.cartier σ
      (originalCartierCommonDualTotalPointH0 C E σ
        (originalCartierTotalCycleClass Gσ c y hy))
      ((originalCartierIdealPointKernel1 C E σ).symm
        (PointPair.seqδ φ S0 hs0 (originalCartierPrimalConeQuotientPointH0 C E σ
          (originalCartierTotalCycleClass CP 0 x hx)))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t,b,hx'⟩ := originalCartierPrimalTensorCycle_coverage C E σ x hx
  let z := (mappingCone.inr (originalCartierTotalDualArrow C E σ)).f (n-1)
    (by simpa only [show n-1=c by have h := C.codimension_add_one; omega] using y)
  have hz : (originalCartierTotalDualCone C E σ).d (n-1) n z = 0 := by
    have hc : n-1=c := by have h := C.codimension_add_one; omega
    have h := congrArg (fun f => f y) (mappingCone.inr (originalCartierTotalDualArrow C E σ)).comm c (c+1)
    simpa only [z,hc,ModuleCat.comp_apply,hy,map_zero] using h.symm
  have hp : originalCartierTotalConePairing C E σ z x =
      originalCartierTotalConePairing C E σ z (originalCartierPrimalTensorCycle C E σ t) := by
    rw [← hx']
    change -(pointDeltaPair% cartierConeRawPairing rσ z
      (originalCartierPrimalTensorCycle C E σ t + (CP).d (-1) 0 b)) = _
    rw [map_add,pointDeltaCycles% cartierConeRaw_rightBoundary rσ z hz b,add_zero]
  have hq : originalCartierTotalCycleClass CP 0 x hx =
      originalCartierTotalCycleClass CP 0 (originalCartierPrimalTensorCycle C E σ t)
        (originalCartierPrimalTensorCycle_closed C E σ t) := by
    subst x
    exact pointDeltaHR% cartierTotalCycleClass_add_boundary CP 0 _
      (originalCartierPrimalTensorCycle_closed C E σ t) b
  rw [hp,hq,originalCartierPrimalConeQuotientPointH0_tensor]
  rw [originalCartierCone_originalPoint_delta,
    originalCartierPrimalTensorCycle_boundaryPointH1]
  congr 1
  apply (originalCartierIdealPointKernel1 C E σ).injective
  rw [LinearEquiv.apply_symm_apply]
  exact originalCartierPrimalTensorCycles_pointConnecting_ideal C E σ t
end ArithCoh.Faltings.RiemannRochConstruction
