import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
import RequestProject.Archimedean.ComplexLineCohomologyFinite

/-! Source-only RR-local application to the original three point image rows.
No degree, Euler increment, genus rank, or signed divisor representation is an input.
The geometric signed O(D) carrier is attached separately; this is its literal
one-point Euler step, retaining both actual H1 terms. -/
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

/-- Rank-nullity on the actual restriction/Ext-connecting image rows. -/
theorem originalPointInsertion_euler
    (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)
    (hN : LocallyRankOne N) :
    (Module.finrank ℂ (pointH C σ N 0) : ℤ) -
        (Module.finrank ℂ (pointH C σ N 1) : ℤ) =
      ((Module.finrank ℂ (pointH C σ (twistDown p.val N) 0) : ℤ) -
        (Module.finrank ℂ (pointH C σ (twistDown p.val N) 1) : ℤ)) + 1 := by
  letI : Module.Finite ℂ (pointH C σ N 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : Module.Finite ℂ (pointH C σ N 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : Module.Finite ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : Module.Finite ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  letI : Module.Finite ℂ (pointH C σ (restrictQuot p.val N) 0) :=
    supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property N hN
  let E₀ := pointFirstRow C σ p N hN
  let E_Q := pointMiddleRow C σ p N hN
  let E₁ := pointLastRow C σ p N hN
  have h₀ := rowFinrank E₀ E₀.chooseSection
  have hQ := rowFinrank E_Q E_Q.chooseSection
  have h₁ := rowFinrank E₁ E₁.chooseSection
  have hpoint : Module.finrank ℂ
      (pointH C σ (restrictQuot p.val N) 0) = 1 := by
    exact supportedH0PointFibre_finrank_one
      (complexFibreMap C σ) p.val p.property N hN
  omega

#print axioms originalPointInsertion_euler
end ArithCoh.Faltings.RiemannRochConstruction
