import FaltingsRROriginalCartierDualBoundaryPointH1
import FaltingsRROriginalCartierConeCycleNormalization

/-! SOURCE ONLY / UNCOMPILED. The original dual Cartier cone, on all of its
actual homology classes, reads the original SI insertion connecting map.
This is upstream of every residue trace and final adjoint theorem. The only
coverage used is the existing coefficient comparison and cycle lift; the
full unit H1 receiver is not replaced by a trace-selected functional. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct nonZeroDivisors
local macro "dualSeqDeltaLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCycleLift
    `ArithCoh.Faltings.RiemannRochConstruction.cartierCochainCycleLift)
local macro "dualSeqDeltaHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualSeqDeltaPair%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "dualSeqDeltaData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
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
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "rR" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO
local notation "CDR" => mappingCone rR
local notation "Z" => LinearMap.ker ((CDR).d c (c+1)).hom
local notation "CD" => originalCartierTotalDualCone C E σ
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "coef" => originalCartierDualConeCoefficients C E σ
local notation "P" => (dualSeqDeltaData% originalPointPolyData) C σ
local notation "TP" => (totT ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "GP" => (totG ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "inrP" => mappingCone.inr (originalCartierTotalPrimalArrow C E σ)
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
local notation "S1" => insertionSequence ι (complexLine C₀ σ SI)
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
    (complexLine C₀ σ SI)) :=
  closedImmersion_unit_epi ι _ (complexLine_locallyRankOne C₀ σ SI hSI)
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app (complexLine C₀ σ SI))

/-- Every original complex dual cone cycle is the image of a scalar-extended
original arithmetic cycle modulo its actual boundary. -/
theorem originalCartierDualTensorCycle_coverage (x : (CD).X c)
    (hx : (CD).d c (c+1) x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ t : ℂ ⊗[R] Z, ∃ b : (CD).X (c-1),
      originalCartierDualTensorCycle C E σ t + (CD).d (c-1) c b = x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierDualConeCoefficients_Hc C E σ
  obtain ⟨v,hv,b,hb⟩ := dualSeqDeltaLift% coef c x hx
  let t := (originalFiniteH0BaseChange (F := ℂ) ((CDR).d c (c+1)).hom).symm ⟨v,hv⟩
  refine ⟨t,b,?_⟩
  have ht : ((F).map ((CDR).sc c).moduleCatLeftHomologyData.i) t = v := by
    change ((originalFiniteH0BaseChange (F := ℂ) ((CDR).d c (c+1)).hom) t).val = v
    rw [LinearEquiv.apply_symm_apply]
  simpa only [originalCartierDualTensorCycle,LinearMap.comp_apply,ht] using hb

private theorem dualSeqDelta_class_cover
    (A : CochainComplex (ModuleCat ℂ) ℤ) (k : ℤ) (v : A.homology k) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ z : A.X k, ∃ hz : A.d k (k+1) z = 0,
      originalCartierTotalCycleClass A k z hz = v := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (A.sc k).homologyπ).1 inferInstance v
  let z := (A.sc k).moduleCatCyclesIso.hom a
  refine ⟨z.val,by simpa using z.property,?_⟩
  change (A.sc k).homologyπ
    ((A.sc k).moduleCatCyclesIso.inv ((A.sc k).moduleCatCyclesIso.hom a)) = _
  rw [← ModuleCat.comp_apply,Iso.hom_inv_id,ModuleCat.id_apply]

/-- Coverage at the exact supported degree, without changing the receiver. -/
theorem originalCartierDualTensorClass_surjective (x : (CD).homology c) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ t : ℂ ⊗[R] Z,
      originalCartierTotalCycleClass CD c (originalCartierDualTensorCycle C E σ t)
        (originalCartierDualTensorCycle_closed C E σ t) = x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨x,hx,rfl⟩ := dualSeqDelta_class_cover CD c x
  obtain ⟨t,b,h⟩ := originalCartierDualTensorCycle_coverage C E σ x hx
  refine ⟨t,?_⟩
  subst x
  exact (dualSeqDeltaHR% cartierTotalCycleClass_add_boundary CD c _
    (originalCartierDualTensorCycle_closed C E σ t) b).symm

/-- All actual dual classes and all actual unit H0 classes. The equation
connects the ORIGINAL cone pairing to the ORIGINAL SI seqδ. It neither
uses nor defines the particular residue trace normalization. -/
theorem originalCartierConeHomologyPairing_dualSeqDelta
    (x : (CD).homology c) (y : (TP).homology 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierConeHomologyPairing C E σ
      ((eqToIso (congrArg (CD).homology
        (show c=n-1 by have h := C.codimension_add_one; omega))).hom x)
      (homologyMap inrP 0 y) =
    originalPointSerrePairing0 C O hO σ
      ((originalCartierDualPointKernel1 C E σ).symm
        (PointPair.seqδ φ S1 hs1 (originalCartierDualConeQuotientPointH0 C E σ x)))
      (originalCartierUnitTotalPointH0 C E σ y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t,rfl⟩ := originalCartierDualTensorClass_surjective C E σ x
  obtain ⟨b,hb,rfl⟩ := dualSeqDelta_class_cover TP 0 y
  have hc : c=n-1 := by have h := C.codimension_add_one; omega
  have hn : c+1=n := by omega
  have tensor_pair (k : ℤ) (hk : k=n-1)
      (v : (CD).X k) (hv : (CD).d k (k+1) v = 0) :
      originalCartierConeHomologyPairing C E σ
        ((eqToIso (congrArg (CD).homology hk)).hom
          (originalCartierTotalCycleClass CD k v hv))
        (homologyMap inrP 0 (originalCartierTotalCycleClass TP 0 b hb)) =
      originalCartierTotalConePairing C E σ
        ((eqToIso (congrArg (CD).X hk)).hom v) ((inrP).f 0 b) := by
    subst k
    simp only [eqToIso_refl,Iso.refl_hom,ModuleCat.id_apply]
    rw [originalCartierTotalCycleClass_map]
    exact originalCartierConeHomologyPairing_totalCycle C E σ v
      (by simpa only [show n-1+1=n by omega] using hv)
      ((inrP).f 0 b) (by rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,
        ModuleCat.comp_apply,hb,map_zero])
  rw [tensor_pair c hc,originalCartierDualConeQuotientPointH0_tensor]
  have hz : (CD).d (n-1) n
      ((eqToIso (congrArg (CD).X hc)).hom (originalCartierDualTensorCycle C E σ t)) = 0 := by
    simpa only [hc,hn] using originalCartierDualTensorCycle_closed C E σ t
  rw [originalCartierCone_originalPoint_q C E σ _ hz b hb]
  have boundary_readback := originalCartierDualTensorCycle_boundaryPointH1 C E σ t
  have hboundary : originalCartierUnitDualTotalPointH1 C E σ
      (originalCartierTotalCycleClass GP (c+1)
        (by simpa only [hn] using
          originalCartierTotalDualBoundary C E σ
            ((eqToIso (congrArg (CD).X hc)).hom (originalCartierDualTensorCycle C E σ t)))
        (by simpa only [hn,show c+2=n+1 by omega] using
          originalCartierTotalDualBoundary_closed C E σ _ hz)) =
      originalCartierDualTensorCyclesUnitH1 C E σ t := by
    simpa only [originalCartierTotalDualBoundary,
      dualSeqDeltaPair% cartierDualConeBoundary_eq,hc,hn,
      eqToIso_refl,Iso.refl_hom,ModuleCat.id_apply] using boundary_readback
  rw [hboundary]
  congr 1
  apply (originalCartierDualPointKernel1 C E σ).injective
  rw [LinearEquiv.apply_symm_apply]
  exact originalCartierDualTensorCycles_pointConnecting_unit C E σ t

end ArithCoh.Faltings.RiemannRochConstruction
