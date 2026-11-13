import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
RR-local constant-metric application on the ORIGINAL pointLambda carriers.
SOURCE ONLY, NOT COMPILED. No norm-family descent or chi increment is assumed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)
  (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)]
  [FiniteDimensional ℂ (pointH C σ N 1)]

/-- Literal multiplication in the original upward insertion norm adds one
point to the exponent. No positivity or pre-existing scaling identity is used. -/
theorem originalPointUpNorm_exp_rescale
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ) (t r : ℝ) :
    pointUpNorm C σ p N hN
        (fun a => Real.exp (-t * r) * ν a)
        (fun v => Real.exp (-t) * κ v) =
      fun b => Real.exp (-t * (r + 1)) * pointUpNorm C σ p N hN ν κ b := by
  funext b
  unfold pointUpNorm pointUpNormWithCoordinate
  have hexp : Real.exp (-t * (r + 1)) =
      Real.exp (-t * r) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Literal division in the original downward insertion norm subtracts one
point from the exponent. The formula remains valid even at zero vectors. -/
theorem originalPointDownNorm_exp_rescale
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ) (t r : ℝ) :
    pointDownNorm C σ p N hN
        (fun b => Real.exp (-t * r) * ν b)
        (fun v => Real.exp (-t) * κ v) =
      fun a => Real.exp (-t * (r - 1)) * pointDownNorm C σ p N hN ν κ a := by
  funext a
  unfold pointDownNorm pointDownNormWithCoordinate
  have hexp : Real.exp (-t * (r - 1)) =
      Real.exp (-t * r) / Real.exp (-t) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp, mul_div_mul_comm]

/-- The same scaled fibre cancels through the actual down/up inverse maps;
there is no extra normalization or diagonal Green value in this operation. -/
theorem originalPointUpDownNorm_exp_cancel
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκ : ∀ v, v ≠ 0 → 0 < κ v) (t r : ℝ) :
    pointUpNorm C σ p N hN
        (pointDownNorm C σ p N hN
          (fun b => Real.exp (-t * r) * ν b)
          (fun v => Real.exp (-t) * κ v))
        (fun v => Real.exp (-t) * κ v) =
      fun b => Real.exp (-t * r) * ν b := by
  exact pointUpNorm_downNorm C σ p N hN _ _
    (fun v hv => mul_pos (Real.exp_pos _) (hκ v hv))

/-- The reverse scaled cancellation retains the same original lower line. -/
theorem originalPointDownUpNorm_exp_cancel
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκ : ∀ v, v ≠ 0 → 0 < κ v) (t r : ℝ) :
    pointDownNorm C σ p N hN
        (pointUpNorm C σ p N hN
          (fun a => Real.exp (-t * r) * ν a)
          (fun v => Real.exp (-t) * κ v))
        (fun v => Real.exp (-t) * κ v) =
      fun a => Real.exp (-t * r) * ν a := by
  exact pointDownNorm_upNorm C σ p N hN _ _
    (fun v hv => mul_pos (Real.exp_pos _) (hκ v hv))

end ArithCoh.Faltings.RiemannRochConstruction

#check ArithCoh.Faltings.RiemannRochConstruction.originalPointUpNorm_exp_rescale
#check ArithCoh.Faltings.RiemannRochConstruction.originalPointDownNorm_exp_rescale
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointUpNorm_exp_rescale
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointDownNorm_exp_rescale
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointUpDownNorm_exp_cancel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalPointDownUpNorm_exp_cancel
