import FaltingsRROriginalCartierCycleLift

/-!
SOURCE ONLY / UNCOMPILED. The degree-one target / degree-zero source
companion of the actual Cartier finite trace. This is the UNIT S3B total
and its direct geometric model trace. There is no common-left map here.
The endpoint retains arbitrary full-H1 representatives, actual H0 cycles,
and the literal Data29 coefficient-extended all-column Laurent pairing.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct
local macro "unitFiniteIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalIdealSerrePairingNaturality
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitPointData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "MO" => commonCechFiniteModel C₀ O hO
local notation "SO" => arithmeticSerreTarget C O hO
local notation "NO" => arithmeticSerreTargetFiniteModel C O hO
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "P" => s3bPolyData R C.dimension G C.dimension_pos
local notation "n" => (C.dimension : ℤ)
local notation "c" => (C.codimension : ℤ)
local notation "TG" => arithmeticSerreGeometricModelTrace C O hO MO NO
local instance : (G).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO

/-- The direct unit model lift in degree zero, before coefficient extension. -/
def originalCartierUnitPrimalTerm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (MO).P0 →ₗ[R]
    (s3bTotalCech R C.dimension G C.dimension_pos).X 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((arithmeticS3BModelLift C O hO MO).f 0).hom.comp
    (((twoTermCochain (MO).d).extendXIso ComplexShape.embeddingUpNat
      (i := 0) (by rfl)).inv.hom)

/-- The direct unit Serre-model lift in total degree N. The same original
geometric roof is used, without the common ideal's left factor. -/
def originalCartierUnitDualTerm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (NO).P1 →ₗ[R]
    (s3bDualTotalCech R C.dimension G C.dimension_pos).X n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (((arithmeticSerreGeometricModelLift C O hO NO ≫
      arithmeticSerreGeometricRoofLeft C O hO).f n).hom).comp
    (((twoTermCochain (NO).d).extendXIso (ComplexShape.embeddingUpIntGE c)
      (i := 1) (by have h := C.codimension_add_one; omega)).inv.hom)

/-- Exact degree-one coordinate of the direct UNIT geometric trace.
The shifted-dual target coordinate evaluates on the original P0 term.
No sign is borrowed from the degree-zero companion. -/
theorem originalCartierUnitFiniteTrace_evaluation (y : (NO).P1) (x : (MO).P0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TG).f1 y x = localTotPairing P n
      (originalCartierUnitDualTerm C y).val
      (originalCartierUnitPrimalTerm C x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hext := congrArg (fun t => t.f n)
    (twoTermMapOfExtension_map c
      (arithmeticSerreGeometricModelTranslatedTrace C O hO MO NO))
  rw [HomologicalComplex.extendMap_f _ _ (i := 1)
    (by have h := C.codimension_add_one; omega)] at hext
  have hcoord := congrArg (fun t =>
    ((twoTermCochain (DRR.dualD (MO).d)).extendXIso
      (ComplexShape.embeddingUpIntGE c) (i := 1)
      (by have h := C.codimension_add_one; omega)).hom.hom
      (t.hom (((twoTermCochain (NO).d).extendXIso
        (ComplexShape.embeddingUpIntGE c) (i := 1)
        (by have h := C.codimension_add_one; omega)).inv.hom y))) hext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ← ModuleCat.comp_apply, Iso.inv_hom_id, Iso.hom_inv_id, ModuleCat.id_apply] at hcoord
  change (TG).f1 y = _ at hcoord
  rw [hcoord]
  have hc : n - 1 = c := by have h := C.codimension_add_one; omega
  simp only [← hc] at *
  simp only [arithmeticSerreGeometricModelTranslatedTrace,
    originalCartierUnitDualTerm, originalCartierUnitPrimalTerm,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, s3bTotalTraceMap,
    finiteModelShiftedDualTwoTermIsoAt, finiteModelShiftedDualTwoTermIso,
    twoTermComplexIsoOfCoordinates, twoTermCoordinateIso,
    dif_neg (show n ≠ n - 1 by omega), dif_pos,
    finiteModelOrdinaryReversedTargetIso, finiteModelShiftedDualTargetIso,
    finiteModelDualOutputIso, dualCxMap, GradedCx.toDualCx, localTotTraceMap,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
    ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rfl

section Complex
variable (σ : K →+* ℂ)
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "Pσ" => (unitPointData% originalPointPolyData) C σ
local notation "TGσ" => originalComplexConeHom (K := K) TG

/-- Actual unit coefficient map in any one original primal total degree. -/
def originalCartierUnitPrimalCoefficients (m : ℤ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totT R C.dimension P (allSlots P) (allSlots_ok P)).X m →ₗ[R]
      (totT ℂ C.dimension Pσ (allSlots Pσ) (allSlots_ok Pσ)).X m :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (unitCoefficient% cartierCoefficientTerm) P m

/-- Actual unit coefficient map in the original transposed total. -/
def originalCartierUnitDualCoefficients (m : ℤ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG R C.dimension P (allSlots P) (allSlots_ok P)).X m →ₗ[R]
      (totG ℂ C.dimension Pσ (allSlots Pσ) (allSlots_ok Pσ)).X m :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (unitCoefficient% cartierCoefficientTerm) (P).dual m

/-- Twice extending the original P0 lift. This is the actual tensor map,
not a newly chosen total or a chosen inverse to its cohomology map. -/
def originalCartierUnitPrimalTermComplex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[R] (MO).P0)) →ₗ[ℂ]
      (totT ℂ C.dimension Pσ (allSlots Pσ) (allSlots_ok Pσ)).X 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (unitCoefficient% cartierExtendFinite) (S := ℂ)
    ((unitCoefficient% cartierExtendFinite) (S := K)
      ((originalCartierUnitPrimalCoefficients C σ 0).comp
        (originalCartierUnitPrimalTerm C)))

/-- Twice extending the direct geometric unit target lift in degree N. -/
def originalCartierUnitDualTermComplex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[R] (NO).P1)) →ₗ[ℂ]
      (totG ℂ C.dimension Pσ (allSlots Pσ) (allSlots_ok Pσ)).X n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (unitCoefficient% cartierExtendFinite) (S := ℂ)
    ((unitCoefficient% cartierExtendFinite) (S := K)
      ((originalCartierUnitDualCoefficients C σ n).comp
        (originalCartierUnitDualTerm C)))

@[simp] theorem originalCartierUnitPrimalTermComplex_tmul
    (z : ℂ) (a : K) (x : (MO).P0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitPrimalTermComplex C σ (z ⊗ₜ[K] (a ⊗ₜ[R] x)) =
      (z * σ a) • originalCartierUnitPrimalCoefficients C σ 0
        (originalCartierUnitPrimalTerm C x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierUnitPrimalTermComplex,
    unitCoefficient% cartierExtendFinite_tmul, LinearMap.comp_apply,
    IsScalarTower.smul_assoc, Algebra.smul_def]

@[simp] theorem originalCartierUnitDualTermComplex_tmul
    (z : ℂ) (a : K) (y : (NO).P1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitDualTermComplex C σ (z ⊗ₜ[K] (a ⊗ₜ[R] y)) =
      (z * σ a) • originalCartierUnitDualCoefficients C σ n
        (originalCartierUnitDualTerm C y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierUnitDualTermComplex,
    unitCoefficient% cartierExtendFinite_tmul, LinearMap.comp_apply,
    IsScalarTower.smul_assoc, Algebra.smul_def]

/-- Scalar extension of the SAME degree-N trace formula. Only the existing
coefficient-pairing theorem is applied on the four pure tensor factors. -/
theorem originalCartierUnitTrace_complex_evaluation
    (y : ℂ ⊗[K] (K ⊗[R] (NO).P1))
    (x : ℂ ⊗[K] (K ⊗[R] (MO).P0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing Pσ n (originalCartierUnitDualTermComplex C σ y).val
      (originalCartierUnitPrimalTermComplex C σ x).val =
    originalComplexDualTerm σ (MO).P0 ((TGσ).f1 y) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero, LinearMap.zero_apply]
  | add y y' hy hy' => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hy, hy']
  | tmul z y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, Submodule.coe_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, Submodule.coe_add,
        LinearMap.add_apply, hy, hy']
    | tmul a y =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, Submodule.coe_zero]
      | add x x' hx hx' => simp only [map_add, Submodule.coe_add, hx, hx']
      | tmul z' x =>
        induction x using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero, Submodule.coe_zero]
        | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add,
            Submodule.coe_add, hx, hx']
        | tmul a' x =>
          simp only [originalCartierUnitDualTermComplex, originalCartierUnitPrimalTermComplex,
            unitCoefficient% cartierExtendFinite_tmul, LinearMap.comp_apply,
            Submodule.coe_smul, map_smul, LinearMap.smul_apply, originalComplexConeHom,
            originalConeScalarExtensionHom, LinearMap.baseChange_tmul,
            originalComplexDualTerm_evaluation]
          rw [← originalCartierUnitFiniteTrace_evaluation C y x]
          have h := (unitCoefficient% cartierCoefficientPairing) (S := ℂ) P n
            (originalCartierUnitDualTerm C y).val (originalCartierUnitPrimalTerm C x).val
          change _ = _ at h
          rw [h]
          simp only [smul_eq_mul, map_mul, Algebra.smul_def]
          ring

/-- Actual PB0, obtained in its own degree from the direct geometric unit
trace, not from PA1. Both original HR augmentations and the full H1 quotient
are retained. No cycle is selected by its pairing value. -/
theorem originalCartierUnitFiniteTrace_pointPairing0
    (y : ℂ ⊗[K] (K ⊗[R] (NO).P1))
    (x : TwoTermH0 (complexDifferential (K := K) (MO).d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing0 C O hO σ
      (originalRRFiniteModelPointH1 C₀ SO
        (arithmeticSerreTarget_locallyRankOne C O hO) NO σ (Submodule.Quotient.mk y))
      (originalRRFiniteModelPointH0 C₀ O hO MO σ x) =
    originalComplexDualTerm σ (MO).P0 ((TGσ).f1 y) x.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change originalComplexDualH1 σ (MO).d
    ((originalS3BComplexTrace C O hO σ).H1map (Submodule.Quotient.mk y)) x = _
  rw [← unitFiniteIso% idealSerreGeometricTrace_H1 C O hO σ (Submodule.Quotient.mk y),
    TwoTermHom.H1map_mk, originalComplexDualH1_evaluation]

/-- Requested terminal unit readback on the SAME Data29 all-column total. -/
theorem originalCartierUnitTrace_pointPairing0
    (y : ℂ ⊗[K] (K ⊗[R] (NO).P1))
    (x : TwoTermH0 (complexDifferential (K := K) (MO).d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing0 C O hO σ
      (originalRRFiniteModelPointH1 C₀ SO
        (arithmeticSerreTarget_locallyRankOne C O hO) NO σ (Submodule.Quotient.mk y))
      (originalRRFiniteModelPointH0 C₀ O hO MO σ x) =
    localTotPairing Pσ n (originalCartierUnitDualTermComplex C σ y).val
      (originalCartierUnitPrimalTermComplex C σ x.val).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierUnitFiniteTrace_pointPairing0,
    originalCartierUnitTrace_complex_evaluation]
end Complex
end ArithCoh.Faltings.RiemannRochConstruction
