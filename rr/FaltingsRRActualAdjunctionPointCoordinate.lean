import FaltingsRRActualAdjunctionUnitCoordinates03
import FaltingsRRActualArithmeticPointDeterminant04

/-! PRIVATE SOURCE ONLY / UNCOMPILED. Scalar extension of the ACTUAL
integral adjunction composite in the exact canonical unit/numerator frames.
No complex pairing or metric is supplied. The original pullback-unit scalar
is retained through the inverse actual unit determinant map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "L" => originalAdjunctionIdealLambda C E
local notation "B" => (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
local notation "W" => originalAdjunctionDualQuotientDet C E
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The previous tensor cancellation applied in the genuine O_E frame. -/
theorem originalAdjunctionCanonicalPairing_stabilized (x : L) (b : B) (v : W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionIntegralStabilized C E hO
      ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b) ⊗ₜ[R] v) =
      originalAdjunctionCanonicalPairing C E hO (b ⊗ₜ[R] v) • x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalAdjunctionIntegralPairing_stabilized]
  rfl

/-- Exact embedded canonical scalar before cohomology contraction. -/
theorem originalAdjunctionCanonicalScalar_complex_stabilized
    (x : L) (b : B) (v : W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
      ((1 : ℂ) ⊗ₜ[R]
        ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b) ⊗ₜ[R] v)) =
      (σ (originalAdjunctionCanonicalScalar C E hO) * σ (b : K) * σ (v : K)) •
        ((1 : ℂ) ⊗ₜ[R] x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [LinearEquiv.baseChange_tmul, originalAdjunctionCanonicalPairing_stabilized]
  rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ]
  have hc := congrArg σ (originalAdjunctionCanonicalPairing_coordinate C E hO b v)
  simp only [map_mul] at hc
  change algebraMap R ℂ (originalAdjunctionCanonicalPairing C E hO (b ⊗ₜ[R] v)) =
    σ (originalAdjunctionCanonicalScalar C E hO) * (σ (b : K) * σ (v : K)) at hc
  rw [hc, mul_assoc]

/-- The SAME scalar, now on the literal original arithmetic ideal's complex
pointLambda via its actual finite cohomology contraction. No determinant norm
is selected here, and the ideal lambda generator is not assumed a free
integral basis. -/
theorem originalAdjunctionCanonicalScalar_point_stabilized
    (x : L) (b : B) (v : W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalArithmeticPointLambdaEquiv C (immersionIdealSheaf E.ι) E.cartier σ
      (((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
        ((1 : ℂ) ⊗ₜ[R]
          ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b) ⊗ₜ[R] v))) =
      (σ (originalAdjunctionCanonicalScalar C E hO) * σ (b : K) * σ (v : K)) •
        originalArithmeticPointLambdaEquiv C (immersionIdealSheaf E.ι) E.cartier σ
          ((1 : ℂ) ⊗ₜ[R] x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalAdjunctionCanonicalScalar_complex_stabilized, map_smul]


/-- An invertible fractional lattice has an actual nonzero INTEGRAL element.
No free rank-one basis of that lattice is chosen or assumed. -/
private theorem originalAdjunctionLattice_nonzero (I : (Submodule R K)ˣ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ b : I, (b : K) ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hn : I.val ≠ ⊥ := Units.ne_zero I
  by_contra! h
  apply hn
  apply bot_unique
  intro z hz
  exact h ⟨z, hz⟩

/-- A genuine integral lambda element remains nonzero on scalar extension,
proved using its EXISTING fractional-lattice coordinate. -/
private theorem originalAdjunctionLambda_nonzero
    (I0 I1 : (Submodule R K)ˣ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ x : LambdaLine I0 I1, ((1 : ℂ) ⊗ₜ[R] x) ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨z, hz⟩ := originalAdjunctionLattice_nonzero (K := K) (I0 * I1⁻¹)
  let x := (lambdaLatticeEquiv I0 I1).symm z
  refine ⟨x, ?_⟩
  intro hx
  have hc := congrArg
    (ArithCoh.DRR.ComplexComparison.extensionCoordinate (F := ℂ) I0 I1) hx
  rw [ArithCoh.DRR.ComplexComparison.extensionCoordinate_tmul, map_zero,
    one_mul, show lambdaLatticeEquiv I0 I1 x = z from
      (lambdaLatticeEquiv I0 I1).apply_symm_apply z] at hc
  exact (map_ne_zero (algebraMap K ℂ)).mpr hz hc

/-- All three generators required by the final scalar cancellation are
constructed inside the original integral lattices. In particular the ideal
lambda generator is not an assumed free integral basis. -/
theorem originalAdjunctionCanonical_nonzero_generators :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ (x : L) (b : B) (v : W),
      originalArithmeticPointLambdaEquiv C (immersionIdealSheaf E.ι) E.cartier σ
        ((1 : ℂ) ⊗ₜ[R] x) ≠ 0 ∧ σ (b : K) ≠ 0 ∧ σ (v : K) ≠ 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let M := commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (immersionIdealSheaf E.ι) E.cartier
  let I0 := (integralDeterminantData R K M.P0).lattice
  let I1 := (integralDeterminantData R K M.P1).lattice
  obtain ⟨x, hx⟩ := originalAdjunctionLambda_nonzero (K := K) σ I0 I1
  obtain ⟨b, hb⟩ := originalAdjunctionLattice_nonzero (K := K) B
  obtain ⟨v, hv⟩ := originalAdjunctionLattice_nonzero (K := K) W
  refine ⟨x, b, v, ?_, (map_ne_zero σ).mpr hb, (map_ne_zero σ).mpr hv⟩
  exact ((originalArithmeticPointLambdaEquiv C (immersionIdealSheaf E.ι)
    E.cartier σ).map_ne_zero_iff).mpr hx


/-- The fixed arithmetic fractional-lattice coordinate on the ORIGINAL
ideal pointLambda. It is used only for scalar extraction, not as a metric. -/
def originalAdjunctionIdealPointCoordinate :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLambda C.toProjectiveFlatRelativeCurve σ
      (complexLine C.toProjectiveFlatRelativeCurve σ (immersionIdealSheaf E.ι)) ≃ₗ[ℂ] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  let M := commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (immersionIdealSheaf E.ι) E.cartier
  let p0 := integralDeterminantData R K M.P0
  let p1 := integralDeterminantData R K M.P1
  (originalArithmeticPointLambdaEquiv C (immersionIdealSheaf E.ι) E.cartier σ).symm.trans
    (ArithCoh.DRR.ComplexComparison.extensionCoordinateIso
      (F := ℂ) p0.lattice p1.lattice)

end ArithCoh.Faltings.RiemannRochConstruction
