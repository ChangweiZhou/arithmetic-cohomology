import FaltingsRROriginalPointSingletonAugmentation
import FaltingsRROriginalArithmeticCurveH0Sections
import FaltingsRRActualAdjunctionSupportedProductEvaluation
import FaltingsRROriginalCartierPrimalPointQuotient

/-! SOURCE ONLY / UNCOMPILED. Read the original arithmetic quotient H0
through its genuine singleton Cech component and original S3B augmentation.
The imported arithmetic embedding H0/sections application is separately
owned. No choice of a supported point value enters these maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex Opposite
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SheafCoh
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.ClosedImmersion
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "pointCechSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointCechData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => C.dimension
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "Q" => restrictQuot E.ι O
local notation "S" => curveInsertionSheafSequence C₀ E O
local notation "CPR" => mappingCone (originalCartierPrimalTotalArrow C E.ι E.cartier)
local notation "Z" => LinearMap.ker ((CPR).d 0 1).hom
local notation "ρ" => baseAction (pnBase R N) (S).X₃
local notation "U" => pnSys R N

/-- The actual common-Cech H0 comparison restricts to its literal singleton
cocycle. This uses the inverse of the existing sheaf-gluing equivalence. -/
theorem originalCartierPrimalArithmeticH0_singleton (x : Z) (i : Fin (N+1)) :
    (Q).presheaf.map (homOfLE (show C.embedding ⁻¹ᵁ stdInter R N {i} ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb Q) ⊤ (originalCartierPrimalCycleArithmeticH0 C E x)) =
    (moduleCechLinearMap (S).g 0 ((pointCechSmart% cartierPrimalB) C E x)).val {i} := by
  let z := (fullCechTruncationKernelEquiv ρ U)
    (originalCartierPrimalConeQuotientSmart C E x)
  let s := (fullCechSectionsEquiv ρ U pnSys_cov).symm z
  have h := congrArg (fun c => c.val.val {i})
    ((fullCechSectionsEquiv ρ U pnSys_cov).apply_symm_apply z)
  change (sys (modAb (S).X₃) U).d (at0 (modAb (S).X₃) U s) {i} = _ at h
  rw [d_at0_singleton] at h
  unfold originalCartierPrimalCycleArithmeticH0 commonCechTruncationH0
  simp only [LinearMap.comp_apply,LinearEquiv.trans_apply]
  rw [originalArithmeticCurveH0_sections]
  change (Q).presheaf.map _
    ((fullCechH0Sections ρ ((U).O ∅))
      ((fullCechH0Sections ρ ((U).O ∅)).symm s)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact h

/-- The middle component of the actual augmented cone is precisely the
original S3B augmentation. The unit row has identity middle component. -/
theorem originalCartierPrimalB_s3b (x : Z) :
    (pointCechSmart% cartierPrimalB) C E x =
      s3bAugmentationNatLinear R N
        (arithmeticSerrePushforward C₀ O hO) C.dimension_pos 0
        (((mappingCone.snd (originalCartierPrimalTotalArrow C E.ι E.cartier)).v
          0 0 (by omega)) x.val) := by
  unfold pointCechSmart% cartierPrimalB pointCechSmart% cartierPrimalImage
    originalCartierPrimalInsertionConeRight originalCartierPrimalConeRight
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,mappingCone.map,
    mappingCone.desc_f, HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
    Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
    Category.comp_id,Category.comp_zero,zero_add]
  change ((pointCechSmart% cartierPNCoordinate) C (S).X₂ 0).hom
    ((s3bAugmentation R N (arithmeticSerrePushforward C₀ O hO) C.dimension_pos).f 0
      (((mappingCone.snd (originalCartierPrimalTotalArrow C E.ι E.cartier)).v
        0 0 (by omega)) x.val)) = _
  exact s3bAugmentation_f_coordinates R N
    (arithmeticSerrePushforward C₀ O hO) C.dimension_pos 0 0 rfl _

end ArithCoh.Faltings.RiemannRochConstruction
