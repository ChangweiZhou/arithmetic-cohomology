import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualAdjunctionUnitCoordinates03
import FaltingsImageRowBaseChange

/-! SOURCE ONLY / UNCOMPILED. The primal quotient in the actual adjunction
composite is converted through the ORIGINAL pullback-unit H0 map. Its
nontrivial determinant is retained until it cancels against the inverse
integral unit-determinant map; no unit frame is declared to have norm one. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
local macro "adjUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualAdjunctionUnitCoordinates03
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "adjTopChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "R" => 𝓞 K
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "d" => curveAcyclicQuotientData C₀ E O (hN := hO)
local notation "u" => originalSupportedUnitDetData C₀ E
local notation "h" => (adjUnit% originalAdjunctionPullbackUnit_rank) C E hO
local notation "g" => (adjUnit% originalAdjunctionPullbackUnitGeneric) C E

/-- The literal scalar-extension square of the actual pullback-unit map. -/
theorem originalAdjunctionPullbackUnit_point :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (baseChangeEquiv (K := ℂ) g).trans
      (originalSupportedUnitPointScalarExtension C₀ E σ) =
    originalSupportedCanonicalPointScalarExtension C₀ E O hO σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro z y
  induction y using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (·+·) hx hy
  | tmul a x =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      baseChangeEquiv, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, (adjUnit% originalAdjunctionPullbackUnitGeneric),
      originalSupportedUnitPointScalarExtension,
      originalSupportedCanonicalPointScalarExtension,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      LinearEquiv.baseChange_tmul, originalSupportedUnitQuotientEquiv,
      originalSupportedQuotientEquiv, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply]

/-- The SAME canonical numerator frame differs from the genuine O_E frame
by the embedded determinant of that actual unit map. -/
theorem originalAdjunctionPullbackUnit_topFrame :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topDetVector (originalSupportedCanonicalPointBasis C₀ E O hO σ) =
      σ (originalAdjunctionPullbackUnitScalar C E hO) •
        topDetVector (originalSupportedUnitPointBasis C₀ E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a := ((d).basis.reindex (finCongr h)).map g
  let b := (u).basis
  let e := originalSupportedUnitPointScalarExtension C₀ E σ
  have hframe :
      ((a.baseChange ℂ).map e) =
        (originalSupportedCanonicalPointBasis C₀ E O hO σ).reindex (finCongr h) := by
    apply Basis.eq_of_apply_eq
    intro i
    have ht := LinearEquiv.congr_fun (originalAdjunctionPullbackUnit_point C E hO σ)
      ((1 : ℂ) ⊗ₜ[K] ((d).basis.reindex (finCongr h) i))
    simpa only [a, Basis.map_apply, Basis.baseChange_apply, Basis.reindex_apply,
      originalSupportedCanonicalPointBasis, LinearEquiv.trans_apply, baseChangeEquiv,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply] using ht
  have hd : ((b.baseChange ℂ).map e).det ((a.baseChange ℂ).map e) =
      σ (originalAdjunctionPullbackUnitScalar C E hO) := by
    change ((b.baseChange ℂ).map e).det
      (fun i => e (1 ⊗ₜ[K] g (((d).basis.reindex (finCongr h)) i))) = _
    rw [imageDensity_det_baseChange_map]
    rfl
  have ht := (adjTopChange%) ((a.baseChange ℂ).map e) ((b.baseChange ℂ).map e)
  rw [hd, hframe, topDetVector_reindex_finCongr] at ht
  exact ht

/-- The inverse integral determinant conversion cancels precisely its own
point-frame scalar. The original unit top vector remains, including its
actual determinant norm in the final residue pairing. -/
theorem originalAdjunctionCanonicalUnitExterior_tmul
    (b : ((u).lattice : Submodule R K)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalArithmeticQuotientPointExterior C E O hO σ
      ((1 : ℂ) ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b) =
      σ (b : K) • topDetVector (originalSupportedUnitPointBasis C₀ E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalArithmeticQuotientPointExterior_tmul, one_mul,
    originalAdjunctionPullbackUnit_topFrame, smul_smul]
  change (σ ((originalAdjunctionPullbackUnitScalar C E hO)⁻¹ * (b : K)) *
    σ (originalAdjunctionPullbackUnitScalar C E hO)) • _ = _
  rw [map_mul, map_inv₀]
  have hn : σ (originalAdjunctionPullbackUnitScalar C E hO) ≠ 0 :=
    (map_ne_zero σ).mpr (originalAdjunctionPullbackUnitScalar_ne_zero C E hO)
  congr 1
  field_simp [hn]
  <;> ring

end ArithCoh.Faltings.RiemannRochConstruction
