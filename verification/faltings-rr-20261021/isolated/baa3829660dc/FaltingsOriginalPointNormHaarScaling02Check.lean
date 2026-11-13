import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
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

-- Exact RR-local consumer of the checked original Haar density owner.
-- SOURCE-ONLY until this complete file receives an exit-zero receipt.
open scoped BigOperators Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
local macro "originalHaarDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

/-- Evaluate an actual rescaled original determinant norm in the original
Haar expression. Both original cohomology lattices and both torsion terms
are unchanged; the infinite-place multiplicity is retained literally. -/
private theorem originalPointNormHaarChi_exp_rescale
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < ν w x)
    (t r : InfinitePlace K → ℝ) :
    (originalHaarDensity% originalPointNormHaarChi) C L hL
        (fun w x => Real.exp (-t w * r w) * ν w x) =
      (originalHaarDensity% originalPointNormHaarChi) C L hL ν +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * t w * r w := by
  have hscaled : ∀ w x, x ≠ 0 →
      0 < Real.exp (-t w * r w) * ν w x := by
    intro w x hx
    exact mul_pos (Real.exp_pos _) (hν w x hx)
  have hlog (w : InfinitePlace K) :
      Real.log (Real.exp (-t w * r w) *
        ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) =
      -t w * r w +
        Real.log (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) := by
    rw [Real.log_mul (Real.exp_ne_zero _)
      (hν w _ ((originalHaarDensity% originalPointVolumeElement_ne_zero) C L hL w.embedding)).ne',
      Real.log_exp]
  have hsum :
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (Real.exp (-t w * r w) *
          ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding))) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding))) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * t w * r w := by
    calc
      _ = ∑ w : InfinitePlace K,
          ((w.mult : ℝ) * Real.log
            (ν w ((originalHaarDensity% originalPointVolumeElement) C L hL w.embedding)) -
            (w.mult : ℝ) * t w * r w) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [hlog]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [(originalHaarDensity% originalPointNormHaarChi_density) C L hL _ hscaled,
    (originalHaarDensity% originalPointNormHaarChi_density) C L hL ν hν, hsum]
  ring

/-- A single actual infinite-place metric change gives its own multiplicity,
not an unweighted or doubled-by-convention logarithm. -/
private theorem originalPointNormHaarChi_exp_rescale_at
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < ν w x)
    (w₀ : InfinitePlace K) (t r : ℝ) :
    (originalHaarDensity% originalPointNormHaarChi) C L hL
        (fun w x => Real.exp (-(if w = w₀ then t else 0) * r) * ν w x) =
      (originalHaarDensity% originalPointNormHaarChi) C L hL ν + (w₀.mult : ℝ) * t * r := by
  classical
  have h := originalPointNormHaarChi_exp_rescale C L hL ν hν
    (fun w => if w = w₀ then t else 0) (fun _ => r)
  simpa only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using h

/-- The norm rescaling is PROVED from the original insertion definition,
then evaluated in Haar chi. No desired chi increment is a premise. -/
private theorem originalConstructedUpHaarChi_exp_rescale
    (p : ∀ w : InfinitePlace K, ComplexRationalPoint C w.embedding)
    (νlower : ∀ w : InfinitePlace K,
      pointLambda C w.embedding
        (ArithCoh.DRR.Divisor.twistDown (p w).val (complexLine C w.embedding L)) → ℝ)
    (κ : ∀ w : InfinitePlace K,
      GeometricComplexPointFibre (complexLine C w.embedding L) (p w).val → ℝ)
    (hν : ∀ w x, x ≠ 0 → 0 < νlower w x)
    (hκ : ∀ w v, v ≠ 0 → 0 < κ w v)
    (t r : InfinitePlace K → ℝ) :
    (originalHaarDensity% originalConstructedUpHaarChi) C L hL p
        (fun w x => Real.exp (-t w * r w) * νlower w x)
        (fun w v => Real.exp (-t w) * κ w v) =
      (originalHaarDensity% originalConstructedUpHaarChi) C L hL p νlower κ +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * t w * (r w + 1) := by
  have hnorm :
      (originalHaarDensity% originalConstructedUpNorm) C L hL p
          (fun w x => Real.exp (-t w * r w) * νlower w x)
          (fun w v => Real.exp (-t w) * κ w v) =
        fun w x => Real.exp (-t w * (r w + 1)) *
          (originalHaarDensity% originalConstructedUpNorm) C L hL p νlower κ w x := by
    funext w x
    letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 0) :=
      ((originalHaarDensity% originalHRPointTopBasis) C L hL w.embedding 0).finiteDimensional_of_finite
    letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 1) :=
      ((originalHaarDensity% originalHRPointTopBasis) C L hL w.embedding 1).finiteDimensional_of_finite
    exact congrFun
      (originalPointUpNorm_exp_rescale C w.embedding (p w)
        (complexLine C w.embedding L)
        (complexLine_locallyRankOne C w.embedding L hL)
        (νlower w) (κ w) (t w) (r w)) x
  change (originalHaarDensity% originalPointNormHaarChi) C L hL _ =
    (originalHaarDensity% originalPointNormHaarChi) C L hL _ + _
  rw [hnorm]
  exact originalPointNormHaarChi_exp_rescale C L hL _
    ((originalHaarDensity% originalConstructedUpNorm_pos) C L hL p νlower κ hν hκ)
    t (fun w => r w + 1)

#print axioms originalPointNormHaarChi_exp_rescale
#print axioms originalPointNormHaarChi_exp_rescale_at
#print axioms originalConstructedUpHaarChi_exp_rescale
end ArithCoh.Faltings.RiemannRochConstruction
