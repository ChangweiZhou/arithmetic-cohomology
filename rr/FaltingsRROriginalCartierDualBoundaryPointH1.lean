import FaltingsRROriginalCartierDualTensorQuotient
import FaltingsRROriginalCartierDualCoefficientBoundary
import FaltingsRROriginalCartierUnitDualH1Augmentation
import FaltingsRROriginalCommonCechH1Naturality
import FaltingsRRActualHaarChiIsoTransport

/-! SOURCE ONLY / UNCOMPILED. The actual degree-c dual cone minus-first
boundary is sent to original SO H1. Both the coefficient boundary and the
right-roof cochain identity are proved on the SAME original arithmetic
cycle module. The first component of canonicalDualInsertionRowIso is
retained and cancelled only by originalAdjunctionDualKernelIso.inv.
No cone boundary is renamed as seq-delta, and no trace or square is assumed. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex HomComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct nonZeroDivisors
local macro "dualBoundarySmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierDualSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualBoundaryPair%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualBoundaryData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "A" => twistDown E.ι SI
local notation "hA" => locallyRankOne_twistDown E.ι SI E.cartier hSI
local notation "aSO" => originalAdjunctionDualKernelIso C E hO
local notation "PF" => Scheme.Modules.pushforward C.embedding
local notation "GSO" => (PF).obj SO
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "rR" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO
local notation "CPR" => mappingCone rR
local notation "UR" => serreCechTotal R C.dimension (arithmeticSerreTruncation C O hO)
local notation "Z" => LinearMap.ker ((CPR).d c (c+1)).hom
local notation "rσ" => originalCartierTotalDualArrow C E σ
local notation "CP" => originalCartierTotalDualCone C E σ
local notation "GP" => (totG ℂ C.dimension
  ((dualBoundaryData% originalPointPolyData) C σ) (allSlots _) (allSlots_ok _)).complex
local notation "coef" => originalCartierDualConeCoefficients C E σ
local notation "aug" => arithmeticSerreGeometricRoofRight C O hO
local notation "ρSO" => baseAction (pnBase R C.dimension) GSO
local notation "U" => pnSys R C.dimension
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local instance : ((PF).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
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
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_separable C₀ E

private def cartierDualArithmeticBoundary : Z →ₗ[R] (UR).X (c+1) :=
  (-(mappingCone.fst rR).1.v c (c+1) rfl).hom.comp
    (LinearMap.ker ((CPR).d c (c+1)).hom).subtype

private theorem cartierDualArithmeticBoundary_closed (x : Z) :
    (UR).d (c+1) (c+2) (cartierDualArithmeticBoundary C E x) = 0 := by
  have h := congrArg (fun f => f x.val)
    (mappingCone.d_fst_v rR c (c+1) (c+2) rfl (by omega))
  simp only [ModuleCat.comp_apply, x.property, map_zero, ModuleCat.neg_apply] at h
  simpa only [cartierDualArithmeticBoundary, LinearMap.comp_apply,
    ModuleCat.neg_apply, map_neg] using h.symm

/-- The actual inverse of the original dual kernel factor is indispensable:
the smart cycle is in A=twistDown SI, whereas the right roof has target SO. -/
private def cartierDualBoundaryCech : Z →ₗ[R] baseCechCycles ρSO U 2 :=
  (commonCechTruncationMap C₀ (aSO).inv).f1.comp
    (originalCartierDualConeKernelSmart C E)

/-- Explicit minus-first/right-roof identity. The original row iso first
factor is (aSO).hom, hence its subsequent (aSO).inv cancels, in that order. -/
private theorem cartierDualBoundaryCech_i (x : Z) :
    (cartierDualBoundaryCech C E x).val =
      (dualBoundarySmart% cartierPNCoordinate C GSO 1).hom
        ((aug).f (c+1) (cartierDualArithmeticBoundary C E x)) := by
  change moduleCechLinearMap ((PF).map (aSO).inv) 1
    (dualBoundarySmart% cartierDualA C E x) = _
  unfold cartierDualArithmeticBoundary
  simp only [LinearMap.comp_apply, ModuleCat.neg_apply]
  simp only [dualBoundarySmart% cartierDualA, dualBoundarySmart% cartierDualImage]
  simp only [originalCartierDualInsertionConeRight, originalCartierDualTranslatedConeRoof,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, mappingCone.map,
    mappingCone.desc_f, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    Category.comp_id, Category.id_comp, comp_zero, zero_comp,
    zero_add, add_zero, map_neg]
  rw [← ModuleCat.comp_apply, ← dualBoundarySmart% cartierPNCoordinate_map C
    ((PF).map (aSO).inv) 1]
  simp only [originalCartierDualInsertionRowIso, canonicalDualInsertionRowIso,
    originalAdjunctionDualKernelIso, Functor.mapIso_hom, ShortComplex.isoMk_hom_τ₁,
    ← Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Functor.map_id,
    Category.comp_id, Category.id_comp, dualBoundarySmart% cartierPNCoordinate,
    arithmeticSerreGeometricRoofRight]
  rfl

private def cartierDualBoundaryComplex (t : ℂ ⊗[R] Z) : ((BC).obj UR).X (c+1) :=
  (cartierDualArithmeticBoundary C E).baseChange ℂ t

private theorem cartierDualBoundaryComplex_closed (t : ℂ ⊗[R] Z) :
    ((BC).obj UR).d (c+1) (c+2) (cartierDualBoundaryComplex C E σ t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp [cartierDualBoundaryComplex]
  | add x y hx hy => simpa only [cartierDualBoundaryComplex, map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierDualBoundaryComplex, LinearMap.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul, cartierDualArithmeticBoundary_closed,
        TensorProduct.tmul_zero]

/-- Apply the existing coefficient triangle square in its literal degree c.
Both triangle arrows are explicitly reduced to minus-first; the additive
base-change commShiftIso has identity components, not a guessed sign. -/
private theorem cartierDualTensorCycle_boundary (t : ℂ ⊗[R] Z) :
    (-(mappingCone.fst rσ).1.v c (c+1) rfl)
      (originalCartierDualTensorCycle C E σ t) =
    (originalCartierUnitDualRoofCoefficient C E σ).f (c+1)
      (cartierDualBoundaryComplex C E σ t) := by
  have hδR : (mappingCone.triangle rR).mor₃.f c =
      -(mappingCone.fst rR).1.v c (c+1) rfl := by
    dsimp [mappingCone.triangle]
    rw [Cochain.rightShift_v _ 1 0 (by omega) c c (by omega) (c+1) rfl]
    simp only [Cochain.neg_v, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_inv, Category.comp_id]
  have hδσ : (mappingCone.triangle rσ).mor₃.f c =
      -(mappingCone.fst rσ).1.v c (c+1) rfl := by
    dsimp [mappingCone.triangle]
    rw [Cochain.rightShift_v _ 1 0 (by omega) c c (by omega) (c+1) rfl]
    simp only [Cochain.neg_v, shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_inv, Category.comp_id]
  let x := ((F).map ((CPR).sc c).moduleCatLeftHomologyData.i) t
  have h := originalCartierDualConeCoefficients_boundary_f C E σ c x
  change (mappingCone.triangle rσ).mor₃.f c ((coef).f c x) =
    (originalCartierUnitDualRoofCoefficient C E σ).f (c+1)
      ((F).map ((mappingCone.triangle rR).mor₃.f c) x) at h
  rw [hδR, hδσ] at h
  have hx : (F).map (-(mappingCone.fst rR).1.v c (c+1) rfl) x =
      cartierDualBoundaryComplex C E σ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp [x, cartierDualBoundaryComplex]
    | add u v hu hv => simpa only [x, map_add] using congrArg₂ (·+·) hu hv
    | tmul z u =>
        simp only [x, ModuleCat.ExtendScalars.map_tmul,
          cartierDualBoundaryComplex, LinearMap.baseChange_tmul,
          cartierDualArithmeticBoundary, LinearMap.comp_apply,
          ShortComplex.moduleCatLeftHomologyData]
        rfl
  simpa only [originalCartierDualTensorCycle, LinearMap.comp_apply, hx, x] using h

private theorem cartierDualTensorCycle_boundary_closed (t : ℂ ⊗[R] Z) :
    (GP).d (c+1) (c+2)
      ((-(mappingCone.fst rσ).1.v c (c+1) rfl)
        (originalCartierDualTensorCycle C E σ t)) = 0 := by
  rw [cartierDualTensorCycle_boundary, ← ModuleCat.comp_apply,
    ← HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
    cartierDualBoundaryComplex_closed, map_zero]

private theorem cartierDualRightRoof_image (t : ℂ ⊗[R] Z) :
    ((BC).map aug).f (c+1) (cartierDualBoundaryComplex C E σ t) =
      originalCartierTranslatedH1Cycle C σ SO ((cartierDualBoundaryCech C E).baseChange ℂ t) := by
  rw [originalCartierTranslatedH1Cycle_eq]
  induction t using TensorProduct.induction_on with
  | zero => simp [cartierDualBoundaryComplex]
  | add x y hx hy => simpa only [cartierDualBoundaryComplex, map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierDualBoundaryComplex, LinearMap.baseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul, ModuleCat.comp_apply]
      apply congrArg (fun a => z ⊗ₜ[R] a)
      apply (dualBoundarySmart% cartierPNCoordinate C GSO 1).toLinearEquiv.injective
      simpa only [dualBoundarySmart% cartierPNCoordinate, ← ModuleCat.comp_apply,
        Iso.inv_hom_id, ModuleCat.id_apply] using (cartierDualBoundaryCech_i C E x).symm

private theorem cartierDualUnitTranslatedH1_boundary (t : ℂ ⊗[R] Z) :
    originalCartierUnitTranslatedPointH1 C σ
      (originalCartierTotalCycleClass ((BC).obj (originalCartierTranslatedCech C SO)) (c+1)
        (((BC).map aug).f (c+1) (cartierDualBoundaryComplex C E σ t))
        (by rw [← ModuleCat.comp_apply, ← HomologicalComplex.Hom.comm,
          ModuleCat.comp_apply, cartierDualBoundaryComplex_closed, map_zero])) =
      originalCartierDualTensorCyclesUnitH1 C E σ t := by
  have hc := congrArg (arithmeticPointH1 C₀ σ SO hSO)
    (originalCartierTranslatedArithmeticH1_cycle C σ SO hSO
      ((cartierDualBoundaryCech C E).baseChange ℂ t))
  have hc' : originalCartierUnitTranslatedPointH1 C σ
      (originalCartierTotalCycleClass ((BC).obj (originalCartierTranslatedCech C SO)) (c+1)
        (((BC).map aug).f (c+1) (cartierDualBoundaryComplex C E σ t))
        (by rw [← ModuleCat.comp_apply, ← HomologicalComplex.Hom.comm,
          ModuleCat.comp_apply, cartierDualBoundaryComplex_closed, map_zero])) =
      arithmeticPointH1 C₀ σ SO hSO
        (((commonCechTruncationH1 C₀ SO hSO).baseChange R ℂ _ _)
          (((LinearMap.range (commonCechTruncation C₀ SO)).mkQ).baseChange ℂ
            ((cartierDualBoundaryCech C E).baseChange ℂ t))) := by
    simpa only [originalCartierUnitTranslatedPointH1, LinearEquiv.trans_apply,
      ← cartierDualRightRoof_image C E σ t] using hc
  rw [hc']
  have hn := actualIsoPointH1_naturality C₀ A SO hA hSO (aSO).inv σ
  change _ = cohomologyLinearMap φ ((PB).map (aSO).inv) 1
    (arithmeticPointH1 C₀ σ A hA
      ((originalCartierDualCycleArithmeticH1 C E).baseChange ℂ t))
  rw [← LinearMap.congr_fun hn]
  apply congrArg (arithmeticPointH1 C₀ σ SO hSO)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
        cartierDualBoundaryCech, LinearMap.comp_apply,
        originalCartierDualCycleArithmeticH1]
      exact congrArg (fun a => z ⊗ₜ[R] a)
        (commonCechTruncationH1_naturality C₀ (aSO).inv hA hSO
          (Submodule.Quotient.mk (originalCartierDualConeKernelSmart C E x)))

private theorem cartierDualTensorCycle_boundaryPointH1_raw (t : ℂ ⊗[R] Z) :
    originalCartierUnitDualTotalPointH1 C E σ
      (originalCartierTotalCycleClass GP (c+1)
        ((-(mappingCone.fst rσ).1.v c (c+1) rfl)
          (originalCartierDualTensorCycle C E σ t))
        (cartierDualTensorCycle_boundary_closed C E σ t)) =
      originalCartierDualTensorCyclesUnitH1 C E σ t := by
  rw [cartierDualTensorCycle_boundary, ← originalCartierTotalCycleClass_map]
  rw [LinearMap.congr_fun (originalCartierUnitDualTotalPointH1_augmentation C E σ)]
  rw [originalCartierTotalCycleClass_map]
  exact cartierDualUnitTranslatedH1_boundary C E σ t

/-- The exact public receiver in originalCartierCone_originalPoint_q.
Only c=n-1 and c+1=n are transported. The actual raw-cone minus sign and
canonical dual-kernel inverse remain those proved above. -/
theorem originalCartierDualTensorCycle_boundaryPointH1 (t : ℂ ⊗[R] Z) :
    originalCartierUnitDualTotalPointH1 C E σ
      (originalCartierTotalCycleClass GP (c+1)
        (by
          have hc : c = n-1 := by have h := C.codimension_add_one; omega
          have hn : c+1 = n := by omega
          simpa only [hc, hn] using originalCartierTotalDualBoundary C E σ
            (by simpa only [hc] using originalCartierDualTensorCycle C E σ t))
        (by
          have hc : c = n-1 := by have h := C.codimension_add_one; omega
          have hn : c+1 = n := by omega
          have hn' : c+2 = n+1 := by omega
          simpa only [hc, hn, hn'] using originalCartierTotalDualBoundary_closed C E σ
            (by simpa only [hc] using originalCartierDualTensorCycle C E σ t)
            (by simpa only [hc, hn] using originalCartierDualTensorCycle_closed C E σ t))) =
      originalCartierDualTensorCyclesUnitH1 C E σ t := by
  have hc : c = n-1 := by have h := C.codimension_add_one; omega
  have hn : c+1 = n := by omega
  have hn' : c+2 = n+1 := by omega
  simpa only [hc, hn, hn', originalCartierTotalDualBoundary,
    dualBoundaryPair% cartierDualConeBoundary_eq,
    dualBoundaryPair% cartierDualConeFirst, ModuleCat.neg_apply] using
    cartierDualTensorCycle_boundaryPointH1_raw C E σ t

end ArithCoh.Faltings.RiemannRochConstruction
