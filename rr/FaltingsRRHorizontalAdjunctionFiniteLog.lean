import FaltingsRRActualAdjunctionUnitCoordinates
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import RequestProject.Faltings.ActualArithmeticChiFinite
import Mathlib.Tactic.Linarith

/-! SOURCE ONLY / UNCOMPILED. Product formula applied to the EXACT original
canonical scalar and its two determinant lattices. This has no metric,
residue norm, adjunction-degree, or chi hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh
open scoped Classical BigOperators nonZeroDivisors TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "DB" => (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
local notation "DW" => originalAdjunctionDualQuotientDet C E
local notation "c" => originalAdjunctionCanonicalScalar C E hO

local notation "R" => 𝓞 K

section FiniteLogGeneric
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] [FaithfulSMul A L]

/-- Generic form of the canonical-product lattice equation: every lattice,
pairing and scalar is a variable, so no concrete term is unfolded. -/
private theorem finiteLog_generic_lattice (I I' J : (Submodule A L)ˣ)
    (P : (I' : Submodule A L) ⊗[A] (J : Submodule A L) ≃ₗ[A] A) (s : L)
    (hs : ∀ z : ↥((I' * J : (Submodule A L)ˣ) : Submodule A L),
      algebraMap A L (((Submodule.tensorEquivMul I' J).symm.trans P) z) = s * (z : L))
    (t : L) (ht : t ≠ 0)
    (hI : (I : Submodule A L) = Submodule.span A {t} * (I' : Submodule A L)) :
    Submodule.span A {s / t} * ((I * J : (Submodule A L)ˣ) : Submodule A L) = 1 := by
  let D := scalarLatticeEquiv t ht (I' : Submodule A L) (I : Submodule A L) hI
  let Q := (TensorProduct.congr D.symm (LinearEquiv.refl A (J : Submodule A L))).trans P
  let e := (Submodule.tensorEquivMul I J).symm.trans Q
  have htm (b : (I : Submodule A L)) (w : (J : Submodule A L)) :
      algebraMap A L (Q (b ⊗ₜ[A] w)) = s / t * ((b : L) * (w : L)) := by
    have h := hs (Submodule.tensorEquivMul I' J (D.symm b ⊗ₜ[A] w))
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    change algebraMap A L (P (D.symm b ⊗ₜ[A] w)) = _
    rw [h]
    change s * (t⁻¹ * (b : L) * (w : L)) = _
    rw [div_eq_mul_inv]
    ring
  have he (z : ↥((I * J : (Submodule A L)ˣ) : Submodule A L)) :
      algebraMap A L (e z) = s / t * (z : L) := by
    obtain ⟨x, rfl⟩ := (Submodule.tensorEquivMul I J).surjective z
    change algebraMap A L (Q ((Submodule.tensorEquivMul I J).symm
      (Submodule.tensorEquivMul I J x))) = _
    rw [LinearEquiv.symm_apply_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero, mul_zero]
    | tmul b w => exact htm b w
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, Submodule.coe_add, mul_add]
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hxz⟩ := Submodule.mem_span_singleton_mul.mp hz
    rw [Submodule.one_eq_range]
    exact ⟨e ⟨x, hx⟩, (he ⟨x, hx⟩).trans hxz⟩
  · intro hz
    rw [Submodule.one_eq_range] at hz
    obtain ⟨r, rfl⟩ := hz
    let x := e.symm r
    refine Submodule.mem_span_singleton_mul.mpr ⟨(x : L), x.property, ?_⟩
    exact (he x).symm.trans (congrArg (algebraMap A L) (e.apply_symm_apply r))

end FiniteLogGeneric

/-- The product-formula input on EXACTLY the denominator used in b_E and the
canonical restriction-H0(SI) numerator (local form of the lemma of the same
content in FaltingsRRActualAdjunctionUnitCoordinates03). -/
private theorem finiteLog_canonicalScalar_lattice :
    Submodule.span R {originalAdjunctionCanonicalScalar C E hO} *
      ((DB * DW : (Submodule R K)ˣ) : Submodule R K) = 1 :=
  finiteLog_generic_lattice _ _ _ (originalAdjunctionIntegralPairing C E hO) _
    (originalAdjunctionGenericScalar_coordinate C E hO) _
    (originalAdjunctionPullbackUnitScalar_ne_zero C E hO)
    (originalAdjunctionPullbackUnit_lattice C E hO)

/-- Same lattice equation, through the existing fractional coordinate map. -/
theorem originalAdjunctionCanonicalScalar_fractional :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      ((ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K) *
        (ActualRR.fractionalCoordinates DW : FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    FractionalIdeal.coe_one, ActualRR.fractionalCoordinates_submodule]
  exact finiteLog_canonicalScalar_lattice C E hO

/-- The exact real norm product, before logarithms. -/
theorem originalAdjunctionCanonicalScalar_normProduct :
    (∏ w : InfinitePlace K, ‖w.embedding c‖ ^ w.mult) *
      ((FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ)) = 1 := by
  have h := congrArg (fun I : FractionalIdeal (𝓞 K)⁰ K => (FractionalIdeal.absNorm I : ℝ))
    (originalAdjunctionCanonicalScalar_fractional C E hO)
  have hc : (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) : ℝ) =
      ∏ w : InfinitePlace K, ‖w.embedding c‖ ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm,
      mixedEmbedding.norm_apply]
    simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]
  simpa only [map_mul, map_one, Rat.cast_mul, Rat.cast_one, hc] using h

/-- Finite input for 2b_E + deg Norm_E(SI): the SAME two canonical lattices
and the SAME scalar from the integral determinant pairing. -/
theorem originalAdjunctionCanonicalScalar_logNormProduct :
    Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
    -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding c‖) := by
  have hB : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DB)))
  have hW : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DW :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
      (Units.ne_zero (ActualRR.fractionalCoordinates DW)))
  have hc (w : InfinitePlace K) : ‖w.embedding c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr
      (originalAdjunctionCanonicalScalar_ne_zero C E hO))
  have h := congrArg Real.log (originalAdjunctionCanonicalScalar_normProduct C E hO)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hc w)))
    (mul_ne_zero hB hW), Real.log_mul hB hW,
    Real.log_prod (fun w _ => pow_ne_zero _ (hc w)), Real.log_one] at h
  simp only [Real.log_pow] at h
  linarith only [h]
end ArithCoh.Faltings.RiemannRochConstruction
