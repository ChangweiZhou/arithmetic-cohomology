import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport

/-! The positive-norm axiom applied only to the literal original point-up map. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

theorem originalPointUpNorm_positive
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ a, a ≠ 0 → 0 < ν a) (hκ : ∀ v, v ≠ 0 → 0 < κ v)
    (t : pointLambda C σ N) (ht : t ≠ 0) :
    0 < pointUpNorm C σ p N hN ν κ t := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  have ha : E.symm t ≠ 0 := by
    intro h
    apply ht
    calc
      t = E (E.symm t) := (E.apply_symm_apply t).symm
      _ = E 0 := congrArg E h
      _ = 0 := LinearEquiv.map_zero E
  change 0 < ν (E.symm t) * κ (e.symm 1)
  exact mul_pos (hν _ ha) (hκ _ (pointFibreFrame_ne_zero C σ p N e))

#print axioms originalPointUpNorm_positive
end ArithCoh.Faltings.RiemannRochConstruction
