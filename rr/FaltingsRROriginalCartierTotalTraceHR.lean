import FaltingsRROriginalCartierFiniteHR

/-! SOURCE ONLY / UNCOMPILED. Read the SAME all-column total trace on
arbitrary homology classes through the inverse of the original finite
quasi-isomorphism. Boundary annihilation is the accepted Laurent chain
identity. Coverage is supplied by the already constructed coefficient
window maps, not by an unsupported finite-image assertion. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor ArithCoh.Projective
open scoped Classical TensorProduct nonZeroDivisors
local macro "finiteHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "totalPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "totalCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "totalCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section TraceDescent
variable {R : Type} [CommRing R] {N : ℕ} (P : PolyData R N) (k : ℤ)
local notation "G" => (totG R N P (allSlots P) (allSlots_ok P)).complex
local notation "T" => (totT R N P (allSlots P) (allSlots_ok P)).complex
local notation "q" => ((N : ℤ)-k)

private theorem cartierTotalTrace_leftBoundary (b : (G).X (k-1))
    (x : (T).X q) (hx : (T).d q (q+1) x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing P k ((G).d (k-1) k b).val x.val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := localTotPairing_chain P (allSlots_ok P) (k-1) b.val x.val b.property
    (by simpa only [sub_add_cancel] using x.property)
  have hx' := congrArg Subtype.val hx
  simp only [GradedCx.complex_d_apply,if_pos rfl,Submodule.coe_zero] at hx'
  simpa only [sub_add_cancel,GradedCx.complex_d_apply,
    if_pos (show k-1+1=k by omega),hx',map_zero,smul_zero] using h

private theorem cartierTotalTrace_rightBoundary (y : (G).X k)
    (hy : (G).d k (k+1) y = 0) (b : (T).X (q-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing P k y.val ((T).d (q-1) q b).val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := localTotPairing_chain P (allSlots_ok P) k y.val b.val y.property
    (by simpa only [show (N : ℤ)-(k+1)=q-1 by omega] using b.property)
  have hy' := congrArg Subtype.val hy
  simp only [GradedCx.complex_d_apply,if_pos rfl,Submodule.coe_zero] at hy'
  simp only [hy',map_zero,LinearMap.zero_apply] at h
  have hs : (((N : ℤ)-k).negOnePow : ℤ) * (((N : ℤ)-k).negOnePow : ℤ) = 1 := by
    exact congrArg Units.val (Int.units_mul_self ((N : ℤ)-k).negOnePow)
  have hh := congrArg (fun a : R => (((N : ℤ)-k).negOnePow : ℤ) • a) h
  simp only [smul_zero,smul_smul,hs,one_smul] at hh
  simpa only [GradedCx.complex_d_apply,if_pos (show q-1+1=q by omega),
    show (N : ℤ)-(k+1)=q-1 by omega] using hh.symm

private def cartierTotalTraceQuotient :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((G).sc k).moduleCatLeftHomologyData.H →ₗ[R]
      Module.Dual R ((T).sc q).moduleCatLeftHomologyData.H := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let onCycles : ((G).sc k).moduleCatLeftHomologyData.K →ₗ[R]
      Module.Dual R ((T).sc q).moduleCatLeftHomologyData.K :=
    LinearMap.mk₂ R (fun y x => localTotPairing P k y.val.val x.val.val)
      (by intro y z x; simp only [Submodule.coe_add,map_add,LinearMap.add_apply])
      (by intro r y x; simp only [Submodule.coe_smul,map_smul,LinearMap.smul_apply])
      (by intro y x z; simp only [Submodule.coe_add,map_add])
      (by intro r y x; simp only [Submodule.coe_smul,map_smul])
  let rightDesc : ((G).sc k).moduleCatLeftHomologyData.K →ₗ[R]
      Module.Dual R ((T).sc q).moduleCatLeftHomologyData.H :=
    { toFun := fun y => (LinearMap.range ((T).sc q).moduleCatToCycles).liftQ (onCycles y) (by
        rintro x ⟨b,rfl⟩
        exact cartierTotalTrace_rightBoundary P k y.val y.property b)
      map_add' := by
        intro y z; ext x; refine Submodule.Quotient.induction_on x ?_; intro x
        exact map_add onCycles y z |> congrArg (fun f => f x)
      map_smul' := by
        intro r y; ext x; refine Submodule.Quotient.induction_on x ?_; intro x
        exact map_smul onCycles r y |> congrArg (fun f => f x) }
  exact (LinearMap.range ((G).sc k).moduleCatToCycles).liftQ rightDesc (by
    rintro y ⟨b,rfl⟩
    ext x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    exact cartierTotalTrace_leftBoundary P k b x.val x.property)

private def cartierTotalHomologyTrace :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (G).homology k →ₗ[R] Module.Dual R ((T).homology q) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (((T).sc q).moduleCatHomologyIso.toLinearEquiv).dualMap.toLinearMap.comp
    ((cartierTotalTraceQuotient P k).comp ((G).sc k).moduleCatHomologyIso.hom.hom)

private theorem cartierTotalHomologyTrace_cycle
    (y : (G).X k) (hy : (G).d k (k+1) y = 0)
    (x : (T).X q) (hx : (T).d q (q+1) x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierTotalHomologyTrace P k
      (originalCartierTotalCycleClass G k y hy)
      (originalCartierTotalCycleClass T q x hx) =
      localTotPairing P k y.val x.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [cartierTotalHomologyTrace,LinearMap.comp_apply,LinearEquiv.dualMap_apply,
    originalCartierTotalCycleClass,← ModuleCat.comp_apply,
    ShortComplex.π_moduleCatCyclesIso_hom,ModuleCat.comp_apply,
    ← ModuleCat.comp_apply,Iso.inv_hom_id,ModuleCat.id_apply]
  rfl
end TraceDescent

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "MI" => commonCechFiniteModel C₀ I hI
local notation "MO" => commonCechFiniteModel C₀ O hO
local notation "SI" => arithmeticSerreTarget C I hI
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I hI
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "NI" => arithmeticSerreTargetFiniteModel C I hI
local notation "NO" => arithmeticSerreTargetFiniteModel C O hO
local notation "c" => (C.codimension : ℤ)
local notation "n" => (C.dimension : ℤ)
local notation "P" => (totalPoint% originalPointPolyData) C σ
local notation "Q" => (totalPoint% originalPointCommonPolyData) C E σ
local notation "TP" => (totT ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "GP" => (totG ℂ C.dimension P (allSlots P) (allSlots_ok P)).complex
local notation "TQ" => (totT ℂ C.dimension Q (allSlots Q) (allSlots_ok Q)).complex
local notation "GQ" => (totG ℂ C.dimension Q (allSlots Q) (allSlots_ok Q)).complex
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

private theorem cartierTranslatedZero {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d : V →ₗ[R] W}
    (M : FiniteProjectiveModel R d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    serreTranslatedFiniteModel M 0 = finiteProjectiveModelComplex M := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold serreTranslatedFiniteModel finiteProjectiveModelComplex
  congr 1
  ext j
  simp

private def cartierPrimalFiniteZeroIso {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d : V →ₗ[R] W}
    (M : FiniteProjectiveModel R d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (BC).obj (serreTranslatedFiniteModel M 0) ≅ (BC).obj (finiteProjectiveModelComplex M) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (BC).mapIso (eqToIso (cartierTranslatedZero M))

private def cartierCommonPrimalLift :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (cartierPrimalFiniteZeroIso σ MI).hom ≫
  originalCartierCommonPrimalFiniteComplexMap C E σ
private def cartierUnitPrimalLift :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (cartierPrimalFiniteZeroIso σ MO).hom ≫
  originalCartierUnitPrimalFiniteComplexMap C E σ

/-- Inverse of the ACTUAL common finite lift, followed by original H1. -/
def originalCartierCommonTotalPointH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TQ).homology 1 ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ I) 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierCommonPrimalFiniteComplexMap_H1 C E σ
  let e := asIso (homologyMap (cartierCommonPrimalLift C E σ) 1)
  exact e.symm.toLinearEquiv.trans (originalCartierFinitePointH1 C₀ I hI MI σ 0)

/-- Inverse of the ACTUAL geometric/common SI finite lift, followed by original H0. -/
def originalCartierCommonDualTotalPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GQ).homology c ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ SI) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierCommonDualFiniteComplexMap_H0 C E σ
  exact (asIso (homologyMap (originalCartierCommonDualFiniteComplexMap C E σ) c)).symm.toLinearEquiv.trans
    (originalCartierFinitePointH0 C₀ SI hSI NI σ c)

/-- The independent unit H0 receiver. -/
def originalCartierUnitTotalPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TP).homology 0 ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := originalCartierUnitPrimalFiniteComplexMap_H0 C E σ
  let e := asIso (homologyMap (cartierUnitPrimalLift C E σ) 0)
  exact e.symm.toLinearEquiv.trans (originalCartierFinitePointH0 C₀ O hO MO σ 0)

/-- The independent SO H1 receiver, with the original translated degree. -/
def originalCartierUnitDualTotalPointH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GP).homology (c+1) ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ SO) 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : QuasiIsoAt (originalCartierUnitDualFiniteComplexMap C E σ) (c+1) := by
    convert originalCartierUnitDualFiniteComplexMap_H1 C E σ using 1 <;>
      have h := C.codimension_add_one <;> omega
  exact (asIso (homologyMap (originalCartierUnitDualFiniteComplexMap C E σ) (c+1))).symm.toLinearEquiv.trans
    (originalCartierFinitePointH1 C₀ SO hSO NO σ c)

private theorem cartierCommonPrimalLift_cycle (x : ℂ ⊗[K] (K ⊗[R] (MI).P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (cartierCommonPrimalLift C E σ).f 1 (originalCartierFiniteH1Cycle σ MI 0 x) =
      originalCartierFinitePrimalTermComplex C E σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp [originalCartierFiniteH1Cycle]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp [originalCartierFiniteH1Cycle]
    | add x y hx hy => simpa only [TensorProduct.tmul_add,map_add] using congrArg₂ (·+·) hx hy
    | tmul a x =>
      simp only [cartierCommonPrimalLift,cartierPrimalFiniteZeroIso,
        originalCartierCommonPrimalFiniteComplexMap,originalCartierFiniteH1Cycle,
        finiteHR% cartierFiniteH1Data,ShortComplex.LeftHomologyData.map_i,
        HomologicalComplex.extend.leftHomologyData_i,twoTermCochainH1Data,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        HomologicalComplex.comp_f,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
        originalCartierCommonPrimalCoefficientMap,totalCoverage% cartierPrimalCoefficientMap,
        totalCoverage% cartierCoefficientDegreeMap,totalCoefficient% cartierExtendFinite_tmul,
        originalCartierFinitePrimalTermComplex,totalCoefficient% cartierExtendFinite_tmul,
        originalCartierFinitePrimalTerm,originalCartierCommonPrimalCoefficients,
        LinearMap.comp_apply,map_smul,smul_smul]
      rfl

private theorem cartierCommonDualLift_cycle
    (y : TwoTermH0 (((NI).d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierCommonDualFiniteComplexMap C E σ).f c
      (originalCartierFiniteH0Cycle σ NI c y) =
      originalCartierFiniteDualTermComplex C E σ y.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨v,rfl⟩ := (finiteHR% cartierDoubleH0ToDirect σ NI).symm.surjective y
  induction v using TensorProduct.induction_on with
  | zero => simp [originalCartierFiniteH0Cycle]
  | add x y hx hy => simpa only [map_add,Submodule.coe_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp [originalCartierCommonDualFiniteComplexMap,originalCartierFiniteH0Cycle,
      finiteHR% cartierFiniteH0Data,finiteHR% cartierDoubleH0ToDirect,
      ShortComplex.LeftHomologyData.map_i,HomologicalComplex.extend.leftHomologyData_i,
      twoTermCochainH0Data,originalFiniteH0BaseChange_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      ModuleCat.ExtendScalars.map_tmul,originalCartierCommonDualCoefficientMap,
      totalCoverage% cartierDualCoefficientMap,totalCoverage% cartierCoefficientDegreeMap,
      totalCoefficient% cartierExtendFinite_tmul,originalCartierFiniteDualTermComplex,
      originalCartierFiniteDualTerm,originalCartierCommonDualCoefficients,
      LinearMap.comp_apply,Algebra.smul_def]

private theorem cartierUnitPrimalLift_cycle
    (x : TwoTermH0 (((MO).d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (cartierUnitPrimalLift C E σ).f 0 (originalCartierFiniteH0Cycle σ MO 0 x) =
      originalCartierUnitPrimalTermComplex C σ x.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨v,rfl⟩ := (finiteHR% cartierDoubleH0ToDirect σ MO).symm.surjective x
  induction v using TensorProduct.induction_on with
  | zero => simp [originalCartierFiniteH0Cycle]
  | add x y hx hy => simpa only [map_add,Submodule.coe_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp [cartierUnitPrimalLift,cartierPrimalFiniteZeroIso,
      originalCartierUnitPrimalFiniteComplexMap,originalCartierFiniteH0Cycle,
      finiteHR% cartierFiniteH0Data,finiteHR% cartierDoubleH0ToDirect,
      ShortComplex.LeftHomologyData.map_i,HomologicalComplex.extend.leftHomologyData_i,
      twoTermCochainH0Data,originalFiniteH0BaseChange_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      ModuleCat.ExtendScalars.map_tmul,originalCartierUnitPrimalCoefficientMap,
      totalCoverage% cartierPrimalCoefficientMap,totalCoverage% cartierCoefficientDegreeMap,
      totalCoefficient% cartierExtendFinite_tmul,originalCartierUnitPrimalTermComplex_tmul,
      originalCartierUnitPrimalTerm,Algebra.smul_def]

private theorem cartierUnitDualLift_cycle (y : ℂ ⊗[K] (K ⊗[R] (NO).P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierUnitDualFiniteComplexMap C E σ).f (c+1)
      (originalCartierFiniteH1Cycle σ NO c y) =
      originalCartierUnitDualTermComplex C σ y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : c+1=n := by have h := C.codimension_add_one; omega
  induction y using TensorProduct.induction_on with
  | zero => simp [originalCartierFiniteH1Cycle]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z y =>
    induction y using TensorProduct.induction_on with
    | zero => simp [originalCartierFiniteH1Cycle]
    | add x y hx hy => simpa only [TensorProduct.tmul_add,map_add] using congrArg₂ (·+·) hx hy
    | tmul a y =>
      simp only [originalCartierUnitDualFiniteComplexMap,originalCartierFiniteH1Cycle,
        finiteHR% cartierFiniteH1Data,ShortComplex.LeftHomologyData.map_i,
        HomologicalComplex.extend.leftHomologyData_i,twoTermCochainH1Data,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        HomologicalComplex.comp_f,ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
        originalCartierUnitDualCoefficientMap,totalCoverage% cartierDualCoefficientMap,
        totalCoverage% cartierCoefficientDegreeMap,totalCoefficient% cartierExtendFinite_tmul,
        originalCartierUnitDualTermComplex_tmul,originalCartierUnitDualTerm,hc,
        map_smul,smul_smul]
      rfl

/-- Exact arbitrary-class Pair1 readback. This is the original S6 pairing,
not a duality map reconstructed from the cone or from a numerical rank. -/
theorem originalCartierCommonTotalTrace_pointPairing1
    (Y : (GQ).homology c) (X : (TQ).homology 1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing1 C I hI σ
      (originalCartierCommonDualTotalPointH0 C E σ Y)
      (originalCartierCommonTotalPointH1 C E σ X) =
      cartierTotalHomologyTrace Q c Y
        ((eqToIso (congrArg (TQ).homology (show (1 : ℤ)=n-c by have h := C.codimension_add_one; omega))).hom X) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : n-c=1 := by have h := C.codimension_add_one; omega
  letI := originalCartierCommonPrimalFiniteComplexMap_H1 C E σ
  letI := originalCartierCommonDualFiniteComplexMap_H0 C E σ
  let ed := (finiteHR% cartierDoubleH0ToDirect σ NI).trans
    ((originalCartierDirectFiniteH0 σ NI c).symm.trans
      (asIso (homologyMap (originalCartierCommonDualFiniteComplexMap C E σ) c)).toLinearEquiv)
  let ep := (finiteHR% cartierDoubleH1ToDirect σ MI).trans
    ((originalCartierDirectFiniteH1 σ MI 0).symm.trans
      (asIso (homologyMap (cartierCommonPrimalLift C E σ) 1)).toLinearEquiv)
  obtain ⟨y,rfl⟩ := ed.surjective Y
  obtain ⟨x,rfl⟩ := ep.surjective X
  induction x using Submodule.Quotient.induction_on with | _ x =>
    have hd := originalCartierTotalCycleClass_map
      (originalCartierCommonDualFiniteComplexMap C E σ) c
      (originalCartierFiniteH0Cycle σ NI c y) (originalCartierFiniteH0Cycle_closed σ NI c y)
    have hp := originalCartierTotalCycleClass_map (cartierCommonPrimalLift C E σ) 1
      (originalCartierFiniteH1Cycle σ MI 0 x) (originalCartierFiniteH1Cycle_closed σ MI 0 x)
    rw [originalCartierFiniteH0Class_cycle,cartierCommonDualLift_cycle] at hd
    rw [originalCartierFiniteH1Class_cycle,cartierCommonPrimalLift_cycle] at hp
    have ht := cartierTotalHomologyTrace_cycle Q c
      (originalCartierFiniteDualTermComplex C E σ y.val)
      (by simpa only [cartierCommonDualLift_cycle] using
        (show (GQ).d c (c+1) ((originalCartierCommonDualFiniteComplexMap C E σ).f c
          (originalCartierFiniteH0Cycle σ NI c y)) = 0 by
          rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,
            originalCartierFiniteH0Cycle_closed,map_zero]))
      (by simpa only [hc] using originalCartierFinitePrimalTermComplex C E σ x)
      (by simpa only [hc,cartierCommonPrimalLift_cycle] using
        (show (TQ).d 1 2 ((cartierCommonPrimalLift C E σ).f 1
          (originalCartierFiniteH1Cycle σ MI 0 x)) = 0 by
          rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,
            originalCartierFiniteH1Cycle_closed,map_zero]))
    have hf := originalCartierCommonTrace_pointPairing1 C E σ y x
    simp only [ed,ep,LinearEquiv.trans_apply,originalCartierFiniteH0Class,
      originalCartierFiniteH1Class] at hd hp ⊢
    rw [hd,hp]
    simpa only [hc,originalCartierCommonDualTotalPointH0,originalCartierCommonTotalPointH1,
      LinearEquiv.trans_apply,← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply,
      originalCartierFinitePointH0_class,originalCartierFinitePointH1_class] using hf.trans ht.symm

/-- Lower readback on ANY fixed common Laurent cycles. In particular it
can consume the actual primal Cartier boundary and arbitrary global SI. -/
theorem originalCartierCommonTotalTrace_pointPairing1_cycle
    (y : (GQ).X c) (hy : (GQ).d c (c+1) y = 0)
    (x : (TQ).X 1) (hx : (TQ).d 1 2 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing1 C I hI σ
      (originalCartierCommonDualTotalPointH0 C E σ (originalCartierTotalCycleClass GQ c y hy))
      (originalCartierCommonTotalPointH1 C E σ (originalCartierTotalCycleClass TQ 1 x hx)) =
      localTotPairing Q c y.val x.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierCommonTotalTrace_pointPairing1]
  have hc : n-c=1 := by have h := C.codimension_add_one; omega
  simpa only [hc] using cartierTotalHomologyTrace_cycle Q c y hy x hx

/-- Independent UNIT Pair0 readback for arbitrary SO total classes. -/
theorem originalCartierUnitTotalTrace_pointPairing0
    (Y : (GP).homology (c+1)) (X : (TP).homology 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing0 C O hO σ
      (originalCartierUnitDualTotalPointH1 C E σ Y)
      (originalCartierUnitTotalPointH0 C E σ X) =
      cartierTotalHomologyTrace P (c+1) Y
        ((eqToIso (congrArg (TP).homology (show (0 : ℤ)=n-(c+1) by have h := C.codimension_add_one; omega))).hom X) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : c+1=n := by have h := C.codimension_add_one; omega
  have hq : n-(c+1)=0 := by omega
  letI := originalCartierUnitPrimalFiniteComplexMap_H0 C E σ
  letI : QuasiIsoAt (originalCartierUnitDualFiniteComplexMap C E σ) (c+1) := by
    simpa only [hc] using originalCartierUnitDualFiniteComplexMap_H1 C E σ
  let ed := (finiteHR% cartierDoubleH1ToDirect σ NO).trans
    ((originalCartierDirectFiniteH1 σ NO c).symm.trans
      (asIso (homologyMap (originalCartierUnitDualFiniteComplexMap C E σ) (c+1))).toLinearEquiv)
  let ep := (finiteHR% cartierDoubleH0ToDirect σ MO).trans
    ((originalCartierDirectFiniteH0 σ MO 0).symm.trans
      (asIso (homologyMap (cartierUnitPrimalLift C E σ) 0)).toLinearEquiv)
  obtain ⟨y,rfl⟩ := ed.surjective Y
  obtain ⟨x,rfl⟩ := ep.surjective X
  induction y using Submodule.Quotient.induction_on with | _ y =>
    have hd := originalCartierTotalCycleClass_map
      (originalCartierUnitDualFiniteComplexMap C E σ) (c+1)
      (originalCartierFiniteH1Cycle σ NO c y) (originalCartierFiniteH1Cycle_closed σ NO c y)
    have hp := originalCartierTotalCycleClass_map (cartierUnitPrimalLift C E σ) 0
      (originalCartierFiniteH0Cycle σ MO 0 x) (originalCartierFiniteH0Cycle_closed σ MO 0 x)
    rw [originalCartierFiniteH1Class_cycle,cartierUnitDualLift_cycle] at hd
    rw [originalCartierFiniteH0Class_cycle,cartierUnitPrimalLift_cycle] at hp
    have ht := cartierTotalHomologyTrace_cycle P (c+1)
      (by simpa only [hc] using originalCartierUnitDualTermComplex C σ y)
      (by simpa only [hc,cartierUnitDualLift_cycle] using
        (show (GP).d (c+1) (c+2) ((originalCartierUnitDualFiniteComplexMap C E σ).f (c+1)
          (originalCartierFiniteH1Cycle σ NO c y)) = 0 by
          rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,
            originalCartierFiniteH1Cycle_closed,map_zero]))
      (by simpa only [hq] using originalCartierUnitPrimalTermComplex C σ x.val)
      (by simpa only [hq,cartierUnitPrimalLift_cycle] using
        (show (TP).d 0 1 ((cartierUnitPrimalLift C E σ).f 0
          (originalCartierFiniteH0Cycle σ MO 0 x)) = 0 by
          rw [← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,
            originalCartierFiniteH0Cycle_closed,map_zero]))
    have hf := originalCartierUnitTrace_pointPairing0 C σ y x
    simp only [ed,ep,LinearEquiv.trans_apply,originalCartierFiniteH0Class,
      originalCartierFiniteH1Class] at hd hp ⊢
    rw [hd,hp]
    simpa only [hc,hq,originalCartierUnitDualTotalPointH1,originalCartierUnitTotalPointH0,
      LinearEquiv.trans_apply,← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply,
      originalCartierFinitePointH0_class,originalCartierFinitePointH1_class] using hf.trans ht.symm

/-- The exact arbitrary-cycle PB0 receiver required by the point residue
normalization. It is independent of that normalization and of SecondTraceRow. -/
theorem originalCartierUnitTotalTrace_pointPairing0_cycle
    (y : (GP).X (c+1)) (hy : (GP).d (c+1) (c+2) y = 0)
    (x : (TP).X 0) (hx : (TP).d 0 1 x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing0 C O hO σ
      (originalCartierUnitDualTotalPointH1 C E σ (originalCartierTotalCycleClass GP (c+1) y hy))
      (originalCartierUnitTotalPointH0 C E σ (originalCartierTotalCycleClass TP 0 x hx)) =
      localTotPairing P (c+1) y.val x.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierUnitTotalTrace_pointPairing0]
  have hq : n-(c+1)=0 := by have h := C.codimension_add_one; omega
  simpa only [hq] using cartierTotalHomologyTrace_cycle P (c+1) y hy x hx
end ArithCoh.Faltings.RiemannRochConstruction
