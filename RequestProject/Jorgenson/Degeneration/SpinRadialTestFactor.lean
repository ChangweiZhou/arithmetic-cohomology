module

public import RequestProject.Jorgenson.Degeneration.SpinRadialTestAdjoint

/-! # The genuine spin radial factor on its original smooth core

The potential multiplier is the actual smooth real function k/(ℓ cosh r).
It preserves the compactly supported test space. Its Hermitian symmetry
and the derivative integration-by-parts identity derive the formal adjoint
of the precise factor already obtained from the spin Dolbeault energy.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

theorem superpotential_contDiff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) :
    ContDiff ℝ ∞ (superpotential ℓ k) :=
  contDiff_const.div (contDiff_const.mul Real.contDiff_cosh)
    (fun r => mul_ne_zero hℓ (Real.cosh_pos r).ne')

/-- Multiplication by the actual real spin superpotential, on smooth compact tests. -/
def testMultiplier (ℓ k : ℝ) (hℓ : ℓ ≠ 0) : RadialTest →ₗ[ℂ] RadialTest where
  toFun f := ⟨fun r => (superpotential ℓ k r : ℂ) * f r,
    (Complex.ofRealCLM.contDiff.comp (superpotential_contDiff hℓ k)).mul f.contDiff,
    f.hasCompactSupport.mul_left, subset_univ _⟩
  map_add' f g := by
    apply TestFunction.ext
    intro r
    exact mul_add _ _ _
  map_smul' c f := by
    apply TestFunction.ext
    intro r
    change (superpotential ℓ k r : ℂ) * (c * f r) = c * ((superpotential ℓ k r : ℂ) * f r)
    ring

@[simp] theorem testMultiplier_apply (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) (r : ℝ) :
    testMultiplier ℓ k hℓ f r = (superpotential ℓ k r : ℂ) * f r := rfl

/-- The original smooth core of the separated spin Dolbeault factor. -/
def testFactor (ℓ k : ℝ) (hℓ : ℓ ≠ 0) : RadialTest →ₗ[ℂ] RadialTest :=
  testDerivLinear - testMultiplier ℓ k hℓ

/-- The formal-adjoint differential expression on the same original core. -/
def testAdjoint (ℓ k : ℝ) (hℓ : ℓ ≠ 0) : RadialTest →ₗ[ℂ] RadialTest :=
  -testDerivLinear - testMultiplier ℓ k hℓ

@[simp] theorem testFactor_apply (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) (r : ℝ) :
    testFactor ℓ k hℓ f r = deriv f r - (superpotential ℓ k r : ℂ) * f r := rfl

@[simp] theorem testAdjoint_apply (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) (r : ℝ) :
    testAdjoint ℓ k hℓ f r = -deriv f r - (superpotential ℓ k r : ℂ) * f r := rfl

theorem testMultiplier_pair (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f g : RadialTest) :
    ⟪testL2 (testMultiplier ℓ k hℓ f), testL2 g⟫_ℂ =
      ⟪testL2 f, testL2 (testMultiplier ℓ k hℓ g)⟫_ℂ := by
  rw [testL2_inner, testL2_inner]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [testMultiplier_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Actual Hermitian formal-adjoint identity for the separated spin core. -/
theorem testFactor_formalAdjoint (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f g : RadialTest) :
    ⟪testL2 (testFactor ℓ k hℓ f), testL2 g⟫_ℂ =
      ⟪testL2 f, testL2 (testAdjoint ℓ k hℓ g)⟫_ℂ := by
  change ⟪testL2Linear (testDeriv f - testMultiplier ℓ k hℓ f), testL2 g⟫_ℂ =
    ⟪testL2 f, testL2Linear (-testDeriv g - testMultiplier ℓ k hℓ g)⟫_ℂ
  simp only [map_sub, map_neg, inner_sub_left, inner_sub_right, inner_neg_right]
  change ⟪testL2 (testDeriv f), testL2 g⟫_ℂ -
    ⟪testL2 (testMultiplier ℓ k hℓ f), testL2 g⟫_ℂ =
      -⟪testL2 f, testL2 (testDeriv g)⟫_ℂ -
        ⟪testL2 f, testL2 (testMultiplier ℓ k hℓ g)⟫_ℂ
  rw [testDeriv_formalAdjoint, testMultiplier_pair]

end ArithCoh.Jorgenson.Degeneration.Spin
