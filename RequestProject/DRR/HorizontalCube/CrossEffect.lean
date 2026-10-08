module

public import RequestProject.DRR.HorizontalCube.Tensor

/-!
# Horizontal CUBE from actual insertion and norms

The determinant cross-effect is not assumed biadditive. Its change under a
positive or negative horizontal divisor factor is proved from insertion,
actual tensor isomorphisms, and finite-flat norm multiplicativity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The actual determinant cross-effect, including `λ(O)`. -/
def CurveLine.cross (L M : CurveLine C) : CommRing.Pic (𝓞 K) :=
  (L.tensor C M).lambda C * (unitLine C).lambda C * (L.lambda C)⁻¹ * (M.lambda C)⁻¹

theorem cross_eq_crossB (L M : CurveLine C) :
    L.cross C M = crossB C L.sheaf M.sheaf L.rankOne M.rankOne := rfl

theorem cross_congr {L L' M M' : CurveLine C}
    (eL : L.sheaf ≅ L'.sheaf) (eM : M.sheaf ≅ M'.sheaf) :
    L.cross C M = L'.cross C M' := by
  unfold CurveLine.cross
  rw [lambda_congr C (M := L'.tensor C M') (sheafTensorIso eL eM),
    lambda_congr C eL, lambda_congr C eM]

theorem cross_symm (L M : CurveLine C) : L.cross C M = M.cross C L := by
  unfold CurveLine.cross
  rw [lambda_congr C (M := M.tensor C L) (tensorCommLineIso _ _ L.rankOne M.rankOne)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem cross_unit_left (N : CurveLine C) : (unitLine C).cross C N = 1 := by
  unfold CurveLine.cross
  rw [lambda_congr C (tensorUnitIso C N)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

theorem cross_unit_right (N : CurveLine C) : N.cross C (unitLine C) = 1 := by
  rw [cross_symm, cross_unit_left]

theorem lambda_tensor (L M : CurveLine C) :
    (L.tensor C M).lambda C =
      L.lambda C * M.lambda C * ((unitLine C).lambda C)⁻¹ * L.cross C M := by
  unfold CurveLine.cross
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem cross_upUnit (E : RelEffCartierDivisor C.f) (N : CurveLine C) :
    ((unitLine C).up C E).cross C N = N.norm C E := by
  have hO : (unitLine C).norm C E = 1 := curveNormLine_unit C E
  unfold CurveLine.cross
  rw [lambda_congr C (upFactorIso C E N), lambda_up, lambda_up, hO]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

theorem cross_downUnit (E : RelEffCartierDivisor C.f) (N : CurveLine C) :
    ((unitLine C).down C E).cross C N = (N.norm C E)⁻¹ := by
  have hO : (unitLine C).norm C E = 1 := curveNormLine_unit C E
  unfold CurveLine.cross
  rw [lambda_congr C (downFactorIso C E N), lambda_down, lambda_down, hO]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

end ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalCube

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- A geometric horizontal divisor and its twist sign (`true` means positive). -/
structure HorizontalStep where
  divisor : RelEffCartierDivisor C.f
  positive : Bool

def HorizontalStep.line (s : HorizontalStep C) : CurveLine C :=
  if s.positive then (unitLine C).up C s.divisor else (unitLine C).down C s.divisor

/-- The cost is the actual restricted norm, or its inverse for a negative twist. -/
def HorizontalStep.cost (s : HorizontalStep C) (N : CurveLine C) : CommRing.Pic (𝓞 K) :=
  if s.positive then N.norm C s.divisor else (N.norm C s.divisor)⁻¹

theorem HorizontalStep.cost_tensor (s : HorizontalStep C) (L M : CurveLine C) :
    s.cost C (L.tensor C M) = s.cost C L * s.cost C M := by
  cases h : s.positive <;> simp only [HorizontalStep.cost, h, Bool.false_eq_true,
    if_false, if_true, norm_tensor, mul_inv]

theorem HorizontalStep.cross (s : HorizontalStep C) (N : CurveLine C) :
    (s.line C).cross C N = s.cost C N := by
  cases h : s.positive <;> simp only [HorizontalStep.line, HorizontalStep.cost, h,
    Bool.false_eq_true, if_false, if_true, cross_upUnit, cross_downUnit]

theorem HorizontalStep.lambda_tensor (s : HorizontalStep C) (N : CurveLine C) :
    ((s.line C).tensor C N).lambda C =
      (s.line C).lambda C * N.lambda C * ((unitLine C).lambda C)⁻¹ * s.cost C N := by
  rw [ArithCoh.DRR.HorizontalIteration.lambda_tensor, s.cross]

/-- The horizontal factor changes the cross-effect by its actual norm cost. -/
theorem HorizontalStep.cross_tensor_left (s : HorizontalStep C) (L N : CurveLine C) :
    ((s.line C).tensor C L).cross C N = L.cross C N * s.cost C N := by
  unfold CurveLine.cross
  rw [lambda_congr C (M := (s.line C).tensor C (L.tensor C N))
      (tensorAssocLineIso _ _ _ (s.line C).rankOne L.rankOne N.rankOne),
    s.lambda_tensor C (L.tensor C N), s.lambda_tensor C L, s.cost_tensor]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- Reciprocity of the two actual finite-flat norm classes, with no disjointness assumption. -/
theorem horizontal_norm_reciprocity (E F : RelEffCartierDivisor C.f) :
    ((unitLine C).up C F).norm C E = ((unitLine C).up C E).norm C F := by
  rw [← cross_upUnit, cross_symm, cross_upUnit]

end ArithCoh.DRR.HorizontalCube
