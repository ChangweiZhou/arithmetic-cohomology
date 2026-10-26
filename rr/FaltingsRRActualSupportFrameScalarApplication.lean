import FaltingsOriginalRestrictionCanonicalPointFrames
import FaltingsImageRowBaseChange

/-! Source-only application of the retained Q-frame changes at the original
complex support. Both numerator and unit scalars are retained, with their
original closed-immersion maps. No metric statement is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
local macro "frameQuot%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frameUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frameVectorChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
/-- The retained arithmetic supported-H0 frame, without changing it to canBasis. -/
def originalSupportedRetainedPointScalarExtension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
    (HR (baseHom C.f) (restrictQuot E.ι N) 0)).trans
      (arithmeticOriginalQuotientH0 C σ E N hN)

def originalSupportedRetainedPointBasis :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((originalSupportedQDetData C E N hN).basis.baseChange ℂ).map
    (originalSupportedRetainedPointScalarExtension C E N hN σ)

/-- Exact cancellation of the existing closed-immersion equivalence inside
its scalar extension. This determines the frame scalar's orientation. -/
private theorem originalSupportedRetainedPointScalarExtension_comp :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (LinearEquiv.baseChange K ℂ _ _ ((frameQuot% originalSupportedGenericEquiv) C E N)).trans
      (originalSupportedCanonicalPointScalarExtension C E N hN σ) =
        originalSupportedRetainedPointScalarExtension C E N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul k x =>
          simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
            LinearEquiv.baseChange_tmul, originalSupportedCanonicalPointScalarExtension,
            originalSupportedRetainedPointScalarExtension,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
          change arithmeticOriginalQuotientH0 C σ E N hN
            ((LinearEquiv.baseChange (𝓞 K) ℂ _ _ (originalSupportedQuotientEquiv C E N).symm)
              ((k • z) ⊗ₜ[𝓞 K] originalSupportedQuotientEquiv C E N x)) = _
          rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
      | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy

/-- The retained numerator exterior vector is σ(c_N) times its SAME canonical
complex vector. The finite-length reindexing contributes no permutation. -/
theorem originalSupportedRetainedPointVector_canonical :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topDetVector (originalSupportedRetainedPointBasis C E N hN σ) =
      σ (originalSupportedBasisChangeScalar C E N hN) •
        topDetVector (originalSupportedCanonicalPointBasis C E N hN σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := (frameQuot% originalSupported_rank) C E N hN
  let b := (originalSupportedQDetData C E N hN).basis.reindex (finCongr r)
  let e := (frameQuot% originalSupportedGenericEquiv) C E N
  let c := (originalSupportedCanonicalDetData C E N hN).basis
  let f := originalSupportedCanonicalPointScalarExtension C E N hN σ
  let a := ((b.map e).baseChange ℂ).map f
  let b' := (c.baseChange ℂ).map f
  have hb : a = (originalSupportedRetainedPointBasis C E N hN σ).reindex (finCongr r) := by
    apply DFunLike.ext
    intro i
    simp only [a, b, Basis.map_apply, Basis.baseChange_apply, Basis.reindex_apply,
      originalSupportedRetainedPointBasis]
    have hc := LinearEquiv.congr_fun (originalSupportedRetainedPointScalarExtension_comp C E N hN σ)
      ((1 : ℂ) ⊗ₜ[K] (originalSupportedQDetData C E N hN).basis ((finCongr r).symm i))
    simpa only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul] using hc
  have hd : b'.det a = σ (originalSupportedBasisChangeScalar C E N hN) := by
    have ha : (a : _ → _) = fun i => f ((1 : ℂ) ⊗ₜ[K] e (b i)) := by
      funext i
      simp only [a, Basis.map_apply, Basis.baseChange_apply]
    rw [ha, imageDensity_det_baseChange_map]
    rfl
  have hv := frameVectorChange% a b'
  rw [hd, hb, topDetVector_reindex_finCongr] at hv
  exact hv

/-- The unit uses its own original restriction-H0 equivalence, not the
numerator's canonical pullback-unit frame or a scalar set equal to one. -/
private theorem originalSupportedUnitPointScalarExtension_comp :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (LinearEquiv.baseChange K ℂ _ _ ((frameUnit% originalSupportedUnitGenericEquiv) C E)).trans
      (originalSupportedUnitPointScalarExtension C E σ) =
        originalSupportedRetainedPointScalarExtension C E (SheafOfModules.unit C.X.ringCatSheaf)
          ((frameUnit% originalSupportedUnitLine) C) σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul z x =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul k x =>
          simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
            LinearEquiv.baseChange_tmul, originalSupportedUnitPointScalarExtension,
            originalSupportedRetainedPointScalarExtension,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
          change arithmeticOriginalQuotientH0 C σ E (SheafOfModules.unit C.X.ringCatSheaf)
            ((frameUnit% originalSupportedUnitLine) C)
            ((LinearEquiv.baseChange (𝓞 K) ℂ _ _ (originalSupportedUnitQuotientEquiv C E).symm)
              ((k • z) ⊗ₜ[𝓞 K] originalSupportedUnitQuotientEquiv C E x)) = _
          rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
      | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy

theorem originalSupportedRetainedUnitPointVector_canonical :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topDetVector (originalSupportedRetainedPointBasis C E (SheafOfModules.unit C.X.ringCatSheaf)
      ((frameUnit% originalSupportedUnitLine) C) σ) =
      σ (originalSupportedUnitBasisChangeScalar C E) •
        topDetVector (originalSupportedUnitPointBasis C E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let r := (frameUnit% originalSupportedUnit_rank) C E
  let b := (originalSupportedUnitQDetData C E).basis.reindex (finCongr r)
  let e := (frameUnit% originalSupportedUnitGenericEquiv) C E
  let c := (originalSupportedUnitDetData C E).basis
  let f := originalSupportedUnitPointScalarExtension C E σ
  let a := ((b.map e).baseChange ℂ).map f
  let b' := (c.baseChange ℂ).map f
  have hb : a = (originalSupportedRetainedPointBasis C E (SheafOfModules.unit C.X.ringCatSheaf)
      ((frameUnit% originalSupportedUnitLine) C) σ).reindex (finCongr r) := by
    apply DFunLike.ext
    intro i
    simp only [a, b, Basis.map_apply, Basis.baseChange_apply, Basis.reindex_apply,
      originalSupportedRetainedPointBasis]
    have hc := LinearEquiv.congr_fun (originalSupportedUnitPointScalarExtension_comp C E σ)
      ((1 : ℂ) ⊗ₜ[K] (originalSupportedUnitQDetData C E).basis ((finCongr r).symm i))
    simpa only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul] using hc
  have hd : b'.det a = σ (originalSupportedUnitBasisChangeScalar C E) := by
    have ha : (a : _ → _) = fun i => f ((1 : ℂ) ⊗ₜ[K] e (b i)) := by
      funext i
      simp only [a, Basis.map_apply, Basis.baseChange_apply]
    rw [ha, imageDensity_det_baseChange_map]
    rfl
  have hv := frameVectorChange% a b'
  rw [hd, hb, topDetVector_reindex_finCongr] at hv
  exact hv
end ArithCoh.Faltings.RiemannRochConstruction
