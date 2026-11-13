import FaltingsRROriginalCartierDualPointBoundary
import FaltingsRROriginalCartierDualQuotientHR

/-! PRIVATE SOURCE ONLY / UNCOMPILED. Literal supported quotient on the
scalar extension of the SAME arithmetic dual cone cycles. Reuses the exact
translated H0 datum and original arithmetic quotient receiver. No new
homology equivalence or supported scalar is chosen. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct nonZeroDivisors
local macro "dualQuotientSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierDualSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualQuotientHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualTranslatedData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierTranslatedH0
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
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
local notation "c" => (C.codimension : ℤ)
local notation "r" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO
local notation "CPR" => mappingCone r
local notation "CZ" => serreSheafCechFunctor R C.dimension ⋙
  (ComplexShape.embeddingUpIntGE c).extendFunctor (ModuleCat R)
local notation "S" => curveInsertionSheafSequence C₀ E SI
local notation "SZ" => (S).map CZ
local notation "qR" => originalCartierDualTranslatedConeQuotient C E.ι E.cartier hO
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
local notation "CP" => originalCartierTotalDualCone C E σ
local notation "coef" => originalCartierDualConeCoefficients C E σ
local notation "Z" => LinearMap.ker ((CPR).d c (c+1)).hom
local notation "Q" => restrictQuot E.ι SI
local notation "ρ" => baseAction (pnBase R C.dimension) (S).X₃
local notation "U" => pnSys R C.dimension
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence ι (complexLine C₀ σ SI)

/-- Middle and quotient components of the canonical dual-row iso are
identities, so these two actual quotient maps agree strictly. -/
theorem originalCartierDualTranslatedConeQuotient_eq_insertion :
    qR = originalCartierDualInsertionConeQuotientTotal C E := by
  apply HomologicalComplex.hom_ext
  intro k
  apply (mappingCone.ext_from_iff r (k+1) k rfl _ _).2
  constructor <;>
    simp [originalCartierDualTranslatedConeQuotient,
      originalCartierDualTranslatedConeRoof,originalCartierDualInsertionConeQuotientTotal,
      originalCartierDualInsertionConeRight,originalCartierDualInsertionRowIso,
      canonicalDualInsertionRowIso,mappingCone.map,Category.assoc]

private abbrev cartierDualQuotientH0Data := dualTranslatedData% cartierTranslatedH0Data C σ Q

/-- The actual complex cone cycle produced by scalar extension of its
original arithmetic cycle module. This is not a choice of representative. -/
def originalCartierDualTensorCycle : (ℂ ⊗[R] Z) →ₗ[ℂ] (CP).X c :=
  ((coef).f c).hom.comp (((F).map ((CPR).sc c).moduleCatLeftHomologyData.i).hom)

theorem originalCartierDualTensorCycle_closed (t : ℂ ⊗[R] Z) :
    (CP).d c (c+1) (originalCartierDualTensorCycle C E σ t) = 0 := by
  have h := congrArg (fun f => f t) (((CPR).sc c).moduleCatLeftHomologyData.map F).wi
  change ((BC).obj CPR).d c (c+1) (((F).map ((CPR).sc c).moduleCatLeftHomologyData.i) t) = 0 at h
  rw [originalCartierDualTensorCycle,LinearMap.comp_apply,
    ← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,h,map_zero]

private theorem cartierDualQuotient_image_tensor (t : ℂ ⊗[R] Z) :
    ((BC).map qR).f c (((F).map ((CPR).sc c).moduleCatLeftHomologyData.i) t) =
    (cartierDualQuotientH0Data C E σ).i
      ((((fullCechTruncationKernelEquiv ρ U).toLinearMap.comp
        (originalCartierDualConeQuotientSmart C E)).baseChange ℂ) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [ModuleCat.ExtendScalars.map_tmul,
      LinearMap.baseChange_tmul,LinearMap.comp_apply,cartierDualQuotientH0Data,
      ShortComplex.LeftHomologyData.map_i,ModuleCat.ExtendScalars.map_tmul]
    apply congrArg (fun a => z ⊗ₜ[R] a)
    apply (dualQuotientSmart% cartierPNCoordinate C (S).X₃ 0).toLinearEquiv.injective
    simp only [originalCartierDualTranslatedConeQuotient_eq_insertion,
      originalCartierDualInsertionConeQuotientTotal,
      HomologicalComplex.comp_f,ModuleCat.comp_apply,mappingCone.descShortComplex,
      mappingCone.desc,HomologicalComplex.extend.leftHomologyData_i,
      fullCechH0Data,ShortComplex.moduleCatLeftHomologyData,
      originalCartierDualConeQuotientSmart,fullCechTruncationKernelEquiv,
      LinearEquiv.coe_ofEq_apply,dualQuotientSmart% cartierDualB,
      dualQuotientSmart% cartierDualImage]
    simpa only [← ModuleCat.comp_apply,Category.assoc,Iso.inv_hom_id_assoc] using
      congrArg (fun f => f ((dualQuotientSmart% cartierDualB) C E x))
        (dualQuotientSmart% cartierPNCoordinate_map C (S).g 0)

/-- The global quotient coordinate reads the SAME original arithmetic
cycle q, not an unrelated class selected by rank or by point trace. -/
theorem originalCartierDualConeQuotientPointH0_tensor (t : ℂ ⊗[R] Z) :
    originalCartierDualConeQuotientPointH0 C E σ
      (originalCartierTotalCycleClass CP c (originalCartierDualTensorCycle C E σ t)
        (originalCartierDualTensorCycle_closed C E σ t)) =
      originalCartierDualTensorCyclesPointH0 C E σ t := by
  letI := originalCartierDualConeCoefficients_Hc C E σ
  let x := ((F).map ((CPR).sc c).moduleCatLeftHomologyData.i) t
  have hx : ((BC).obj CPR).d c (c+1) x = 0 :=
    congrArg (fun f => f t) (((CPR).sc c).moduleCatLeftHomologyData.map F).wi
  change originalCartierDualTranslatedQuotientPointH0 C E σ
    (homologyMap ((BC).map qR) c
      (inv (homologyMap coef c)
        (originalCartierTotalCycleClass CP c ((coef).f c x) _))) = _
  rw [← originalCartierTotalCycleClass_map coef c x hx,
    ← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply,
    originalCartierTotalCycleClass_map,cartierDualQuotient_image_tensor,
    dualQuotientHR% cartierTotalCycleClass_data]
  change originalCartierDualTranslatedQuotientPointH0 C E σ
    ((cartierDualQuotientH0Data C E σ).homologyIso.inv _) = _
  simp only [originalCartierDualTranslatedQuotientPointH0,
    originalCartierTranslatedArithmeticH0,LinearEquiv.trans_apply,
    CategoryTheory.Iso.toLinearEquiv_apply,← ModuleCat.comp_apply,Iso.inv_hom_id,
    ModuleCat.id_apply,ShortComplex.LeftHomologyData.map_π,fullCechH0Data,
    HomologicalComplex.extend.leftHomologyData_π]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,
      LinearMap.comp_apply,LinearEquiv.symm_apply_apply,
      originalCartierDualTensorCyclesPointH0,originalCartierDualCycleArithmeticH0]
    rfl
end ArithCoh.Faltings.RiemannRochConstruction
