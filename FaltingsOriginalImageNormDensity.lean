import FaltingsOriginalImageGeneratorCongruence
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Direct Faltings Haar-density increment on the original point insertion.
The determinant scalar is computed from the actual three image rows. The norm
identity is the existing pointDownNorm theorem, not an isometry premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.FiniteHermitian ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
  [FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0)]
  (bA0 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (twistDown p.val N) 0))) ℂ
    (pointH C σ (twistDown p.val N) 0))
  (bB0 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ N 0))) ℂ (pointH C σ N 0))
  (bQ : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (restrictQuot p.val N) 0))) ℂ
    (pointH C σ (restrictQuot p.val N) 0))
  (bA1 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ (twistDown p.val N) 1))) ℂ
    (pointH C σ (twistDown p.val N) 1))
  (bB1 : Module.Basis (Fin (Module.finrank ℂ (pointH C σ N 1))) ℂ (pointH C σ N 1))

/-- The computed image-row scalar evaluates the original point norm law. -/
theorem originalPointHaarTransition_norm
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ *
        ν (detLineVector bB0 bB1) =
      pointDownNorm C σ p N hN ν κ (detLineVector bA0 bA1) *
        κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ)) := by
  have he := originalPointHaarTransition_generator C σ p N hN bA0 bB0 bQ bA1 bB1
  have hi := pointDownNorm_isometry C σ p N hN ν κ hν hκ hκpos
    (detLineVector bA0 bA1)
    (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ))
  rw [complexPointGeometricInsertion_tmul, he, hν] at hi
  exact hi

/-- This is the local density ratio entering the literal H0−H1 Haar χ. -/
theorem originalPointHaarTransition_norm_ratio
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    ν (detLineVector bB0 bB1) =
      (pointDownNorm C σ p N hN ν κ (detLineVector bA0 bA1) *
        κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ))) /
      ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ := by
  apply (eq_div_iff (norm_ne_zero_iff.mpr
    (originalPointHaarTransitionScalar_ne_zero C σ p N hN bA0 bB0 bQ bA1 bB1))).mpr
  rw [mul_comm]
  exact originalPointHaarTransition_norm C σ p N hN bA0 bB0 bQ bA1 bB1
    ν κ hν hκ hκpos

/-- The same computed scalar for the constructed upward norm, so the source
norm can be the arbitrary already-constructed lower determinant norm. -/
theorem originalPointHaarTransition_up_norm
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v) :
    ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ *
        pointUpNorm C σ p N hN ν κ (detLineVector bB0 bB1) =
      ν (detLineVector bA0 bA1) *
        κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ)) := by
  have he := originalPointHaarTransition_generator C σ p N hN bA0 bB0 bQ bA1 bB1
  have hi := pointUpNorm_isometry C σ p N hN ν κ hν hκ
    (detLineVector bA0 bA1)
    (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ))
  rw [complexPointGeometricInsertion_tmul, he,
    pointUpNorm_smul C σ p N hN ν κ hν] at hi
  exact hi

theorem originalPointHaarTransition_up_norm_ratio
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v) :
    pointUpNorm C σ p N hN ν κ (detLineVector bB0 bB1) =
      (ν (detLineVector bA0 bA1) *
        κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ))) /
      ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ := by
  apply (eq_div_iff (norm_ne_zero_iff.mpr
    (originalPointHaarTransitionScalar_ne_zero C σ p N hN bA0 bB0 bQ bA1 bB1))).mpr
  rw [mul_comm]
  exact originalPointHaarTransition_up_norm C σ p N hN bA0 bB0 bQ bA1 bB1
    ν κ hν hκ

private theorem originalPointFrame_ne_zero
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n m : ℕ} (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W) :
    detLineVector a b ≠ 0 := by
  intro h
  have hc := detLineCoordinate_detLineVector a b
  rw [h, LinearEquiv.map_zero] at hc
  exact zero_ne_one hc

/-- The exact logarithmic correction, with no unknown phase or metric square. -/
theorem originalPointHaarTransition_log
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hνpos : ∀ b, b ≠ 0 → 0 < ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    Real.log (ν (detLineVector bB0 bB1)) =
      Real.log (pointDownNorm C σ p N hN ν κ (detLineVector bA0 bA1)) +
        Real.log (κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ))) -
      Real.log ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ := by
  have hc : ‖originalPointHaarTransitionScalar C σ p N hN bA0 bB0 bQ bA1 bB1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (originalPointHaarTransitionScalar_ne_zero C σ p N hN bA0 bB0 bQ bA1 bB1)
  have hb : ν (detLineVector bB0 bB1) ≠ 0 :=
    (hνpos _ (originalPointFrame_ne_zero bB0 bB1)).ne'
  have hprod := originalPointHaarTransition_norm C σ p N hN bA0 bB0 bQ bA1 bB1
    ν κ hν hκ hκpos
  have hp : pointDownNorm C σ p N hN ν κ (detLineVector bA0 bA1) *
      κ (pointQuotientDetFibreEquiv C σ p N hN (detVector bQ)) ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero hc hb
  rw [originalPointHaarTransition_norm_ratio C σ p N hN bA0 bB0 bQ bA1 bB1
    ν κ hν hκ hκpos, Real.log_div hp hc,
    Real.log_mul (mul_ne_zero_iff.mp hp).1 (mul_ne_zero_iff.mp hp).2]

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointHaarTransition_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointHaarTransition_up_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointHaarTransition_log
