import RequestProject.Faltings.OriginalInsertionHaarProduct

/-! The weighted complex absolute value of the literal three retained row
matrices. This does not identify their scalar with the original complex image
insertion: that geometric arrow/frame comparison remains a separate application.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped BigOperators Classical
local macro "weightedFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "weightedLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "weightedMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "weightedActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "weightedProduct%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarProduct
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The first-times-last-over-middle scalar of the exact retained original
integral splittings, expressed in their unchanged generic coordinate frames. -/
def originalInsertionGenericRowScalar : K := by
  letI := (weightedActual% actualMiddleQ_finite) C E N hN
  letI := (weightedActual% actualMiddleQ_projective) C E N hN
  exact ((weightedFirst% originalFirstMatrix) C E N hN).det *
    ((weightedLast% originalLastMatrix) C E N hN).det /
    ((weightedMiddle% originalMiddleMatrix) C E N hN).det

/-- The real Haar multiplier is the weighted complex absolute value of these
same matrices. No complex insertion compatibility is assumed or asserted here. -/
theorem originalInsertionGenericRowScalar_weightedNorm :
    (∏ w : InfinitePlace K,
      ‖w.embedding (originalInsertionGenericRowScalar C E N hN)‖ ^ w.mult) =
      (weightedProduct% originalInsertionFirstHaarFactor) C E N hN *
        (weightedProduct% originalInsertionLastHaarFactor) C E N hN /
        (weightedProduct% originalInsertionMiddleHaarFactor) C E N hN := by
  letI := (weightedActual% actualMiddleQ_finite) C E N hN
  letI := (weightedActual% actualMiddleQ_projective) C E N hN
  change (∏ w : InfinitePlace K,
      ‖w.embedding (((weightedFirst% originalFirstMatrix) C E N hN).det *
        ((weightedLast% originalLastMatrix) C E N hN).det /
        ((weightedMiddle% originalMiddleMatrix) C E N hN).det)‖ ^ w.mult) =
    (∏ w : InfinitePlace K,
      (w ((weightedFirst% originalFirstMatrix) C E N hN).det) ^ w.mult) *
    (∏ w : InfinitePlace K,
      (w ((weightedLast% originalLastMatrix) C E N hN).det) ^ w.mult) /
    (∏ w : InfinitePlace K,
      (w ((weightedMiddle% originalMiddleMatrix) C E N hN).det) ^ w.mult)
  simp only [map_div₀, map_mul, norm_div, norm_mul, InfinitePlace.norm_embedding_eq,
    div_pow, mul_pow,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]

#print axioms originalInsertionGenericRowScalar_weightedNorm
end ArithCoh.Faltings.RiemannRochConstruction
