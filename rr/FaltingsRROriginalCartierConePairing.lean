import FaltingsRRPointOriginalData36
import RequestProject.SerreLambda.PolyTotalTraceNaturality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! SOURCE ONLY / UNCOMPILED. The pairing on the TWO LITERAL original
Cartier cones. The common-to-unit polynomial matrix and its transpose are
unchanged. No homotopy is selected. The raw cone pairing has two PLUS
summands; the normalized pairing is its negative, because the original
mapping-cone triangle is minus the first projection. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex HomComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/- Only this file's component calculation is private-polymorphic. Its public
receiver below fixes the original common S3B matrix, not a supplied square. -/
section Components
variable {R : Type} [CommRing R] {N : ℕ} {P Q : PolyData R N}
  (f : PolyDataHom Q P)
local notation "TP" => (totT R N P (allSlots P) (allSlots_ok P)).complex
local notation "TQ" => (totT R N Q (allSlots Q) (allSlots_ok Q)).complex
local notation "GP" => (totG R N P (allSlots P) (allSlots_ok P)).complex
local notation "GQ" => (totG R N Q (allSlots Q) (allSlots_ok Q)).complex
local notation "CP" => mappingCone f.primalTotalMap
local notation "CD" => mappingCone f.dualTotalMap

private def cartierConeFirst (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TQ).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (mappingCone.fst f.primalTotalMap).1.v 0 1 (by omega) x
private def cartierConeSecond (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TP).X 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (mappingCone.snd f.primalTotalMap).v 0 0 (by omega) x
private def cartierDualConeFirst (z : (CD).X ((N : ℤ)-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GP).X N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (mappingCone.fst f.dualTotalMap).1.v ((N : ℤ)-1) N (by omega) z
private def cartierDualConeSecond (z : (CD).X ((N : ℤ)-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GQ).X ((N : ℤ)-1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (mappingCone.snd f.dualTotalMap).v ((N : ℤ)-1) ((N : ℤ)-1) (by omega) z

private def cartierConeRawPairing :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (CD).X ((N : ℤ)-1) →ₗ[R] Module.Dual R ((CP).X 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  LinearMap.mk₂ R (fun z x =>
    localTotPairing P N (cartierDualConeFirst f z).val (cartierConeSecond f x).val +
    localTotPairing Q ((N : ℤ)-1) (cartierDualConeSecond f z).val
      (cartierConeFirst f x).val)
    (by intro z z' x; simp [cartierDualConeFirst, cartierDualConeSecond, map_add]; abel)
    (by intro r z x; simp [cartierDualConeFirst, cartierDualConeSecond, map_smul, smul_add])
    (by intro z x x'; simp [cartierConeFirst, cartierConeSecond, map_add]; abel)
    (by intro r z x; simp [cartierConeFirst, cartierConeSecond, map_smul, smul_add])

private theorem cartierConeRawPairing_inr_left (v : (GQ).X ((N : ℤ)-1)) (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierConeRawPairing f ((mappingCone.inr f.dualTotalMap).f ((N : ℤ)-1) v) x =
      localTotPairing Q ((N : ℤ)-1) v.val (cartierConeFirst f x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [cartierConeRawPairing, LinearMap.mk₂_apply, cartierDualConeFirst,
    cartierDualConeSecond, ← ModuleCat.comp_apply, mappingCone.inr_f_fst_v,
    mappingCone.inr_f_snd_v, ModuleCat.zero_apply, ModuleCat.id_apply,
    Submodule.coe_zero, map_zero, LinearMap.zero_apply, zero_add]

private theorem cartierConeRawPairing_inr_right (z : (CD).X ((N : ℤ)-1)) (b : (TP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierConeRawPairing f z ((mappingCone.inr f.primalTotalMap).f 0 b) =
      localTotPairing P N (cartierDualConeFirst f z).val b.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [cartierConeRawPairing, LinearMap.mk₂_apply, cartierConeFirst,
    cartierConeSecond, ← ModuleCat.comp_apply, mappingCone.inr_f_fst_v,
    mappingCone.inr_f_snd_v, ModuleCat.zero_apply, ModuleCat.id_apply,
    Submodule.coe_zero, map_zero, add_zero]

/-- The original triangle boundary, in its literal source term. -/
private def cartierConeBoundary (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TQ).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((TQ).shiftFunctorObjXIso 1 0 1 (by omega)).hom
    ((mappingCone.triangle f.primalTotalMap).mor₃.f 0 x)
private def cartierDualConeBoundary (z : (CD).X ((N : ℤ)-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (GP).X N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((GP).shiftFunctorObjXIso 1 ((N : ℤ)-1) N (by omega)).hom
    ((mappingCone.triangle f.dualTotalMap).mor₃.f ((N : ℤ)-1) z)

private theorem cartierConeBoundary_eq (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierConeBoundary f x = -cartierConeFirst f x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hid := congrArg (fun g => g x) (mappingCone.id_X f.primalTotalMap 0 1 (by omega))
  rw [← hid]
  simp only [cartierConeBoundary, cartierConeFirst, ModuleCat.add_apply,
    ModuleCat.comp_apply, ModuleCat.id_apply, map_add]
  simp only [← ModuleCat.comp_apply, mappingCone.inl_v_triangle_mor₃_f,
    mappingCone.inr_f_triangle_mor₃_f, mappingCone.inl_v_fst_v,
    mappingCone.inr_f_fst_v, ModuleCat.zero_apply, ModuleCat.id_apply,
    Preadditive.neg_comp, Iso.inv_hom_id, ModuleCat.neg_apply,
    map_zero, add_zero, neg_zero]

private theorem cartierDualConeBoundary_eq (z : (CD).X ((N : ℤ)-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierDualConeBoundary f z = -cartierDualConeFirst f z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hid := congrArg (fun g => g z)
    (mappingCone.id_X f.dualTotalMap ((N : ℤ)-1) N (by omega))
  rw [← hid]
  simp only [cartierDualConeBoundary, cartierDualConeFirst, ModuleCat.add_apply,
    ModuleCat.comp_apply, ModuleCat.id_apply, map_add]
  simp only [← ModuleCat.comp_apply, mappingCone.inl_v_triangle_mor₃_f,
    mappingCone.inr_f_triangle_mor₃_f, mappingCone.inl_v_fst_v,
    mappingCone.inr_f_fst_v, ModuleCat.zero_apply, ModuleCat.id_apply,
    Preadditive.neg_comp, Iso.inv_hom_id, ModuleCat.neg_apply,
    map_zero, add_zero, neg_zero]

private theorem cartierConeRawPairing_delta_left
    (v : (GQ).X ((N : ℤ)-1)) (x : (CP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    -(cartierConeRawPairing f ((mappingCone.inr f.dualTotalMap).f ((N : ℤ)-1) v) x) =
      localTotPairing Q ((N : ℤ)-1) v.val (cartierConeBoundary f x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [cartierConeRawPairing_inr_left, cartierConeBoundary_eq]
  simp only [Submodule.coe_neg, map_neg]

private theorem cartierConeRawPairing_delta_right
    (z : (CD).X ((N : ℤ)-1)) (b : (TP).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    -(cartierConeRawPairing f z ((mappingCone.inr f.primalTotalMap).f 0 b)) =
      localTotPairing P N (cartierDualConeBoundary f z).val b.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [cartierConeRawPairing_inr_right, cartierDualConeBoundary_eq]
  simp only [Submodule.coe_neg, map_neg, LinearMap.neg_apply]
end Components

local macro "cartierPointData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- The same original coefficient-extended common-to-unit matrix. -/
abbrev originalCartierTotalPrimalArrow :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((cartierPointData% originalPointCommonRightPolyHom) C E σ).primalTotalMap
abbrev originalCartierTotalDualArrow :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((cartierPointData% originalPointCommonRightPolyHom) C E σ).dualTotalMap
abbrev originalCartierTotalPrimalCone :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  mappingCone (originalCartierTotalPrimalArrow C E σ)
abbrev originalCartierTotalDualCone :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  mappingCone (originalCartierTotalDualArrow C E σ)

/-- Raw +/+ evaluation on the literal original Cartier cones. -/
def originalCartierTotalConeRawPairing :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierTotalDualCone C E σ).X ((C.dimension : ℤ)-1) →ₗ[ℂ]
      Module.Dual ℂ ((originalCartierTotalPrimalCone C E σ).X 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierConeRawPairing ((cartierPointData% originalPointCommonRightPolyHom) C E σ)

/-- The actual trace-normalized sign, fixed by the two original triangles.
This is NOT a point normalization or a chosen perfect form. -/
def originalCartierTotalConePairing :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierTotalDualCone C E σ).X ((C.dimension : ℤ)-1) →ₗ[ℂ]
      Module.Dual ℂ ((originalCartierTotalPrimalCone C E σ).X 0) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  -originalCartierTotalConeRawPairing C E σ

/-- Actual first triangle boundary, including its minus sign. -/
abbrev originalCartierTotalPrimalBoundary :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierConeBoundary ((cartierPointData% originalPointCommonRightPolyHom) C E σ)
abbrev originalCartierTotalDualBoundary :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierDualConeBoundary ((cartierPointData% originalPointCommonRightPolyHom) C E σ)

/-- The SECOND adjoint identity already holds on the literal original
cochains. There is no naturality homotopy, cup map, or scalar premise. -/
theorem originalCartierTotalConePairing_delta
    (y : (totG ℂ C.dimension
      ((cartierPointData% originalPointCommonPolyData) C E σ)
      (allSlots _) (allSlots_ok _)).X ((C.dimension : ℤ)-1))
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ
      ((mappingCone.inr (originalCartierTotalDualArrow C E σ)).f
        ((C.dimension : ℤ)-1) y) x =
      localTotPairing ((cartierPointData% originalPointCommonPolyData) C E σ)
        ((C.dimension : ℤ)-1) y.val (originalCartierTotalPrimalBoundary C E σ x).val :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierConeRawPairing_delta_left
    ((cartierPointData% originalPointCommonRightPolyHom) C E σ) y x

/-- The FIRST identity has the same normalization and the same triangle sign. -/
theorem originalCartierTotalConePairing_q
    (z : (originalCartierTotalDualCone C E σ).X ((C.dimension : ℤ)-1))
    (b : (totT ℂ C.dimension ((cartierPointData% originalPointPolyData) C σ)
      (allSlots _) (allSlots_ok _)).X 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalConePairing C E σ z
      ((mappingCone.inr (originalCartierTotalPrimalArrow C E σ)).f 0 b) =
      localTotPairing ((cartierPointData% originalPointPolyData) C σ)
        C.dimension (originalCartierTotalDualBoundary C E σ z).val b.val :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierConeRawPairing_delta_right
    ((cartierPointData% originalPointCommonRightPolyHom) C E σ) z b
end ArithCoh.Faltings.RiemannRochConstruction
