module

public import RequestProject.Jorgenson.ModelHeat.SpinFermiDistance
public import RequestProject.Jorgenson.Degeneration.SpinCylinderMovingGaussianBound

/-!
# Codex's actual spin cylinder kernel: Gaussian decay in the intrinsic distance

Codex's `physicalCylinderHeatKernel_moving_gaussian` bounds the actual spin cylinder heat kernel,
the mode series identified with the operator semigroup, in Fermi coordinates `(r, θ)`:
`‖K_ℓ(t; p, q)‖ ≤ C(W,t)/(2π) · e^{-(r_q - r_p)²/(16t)}`, uniformly in `ℓ ≠ 0`, provided both
points have warp `|ℓ cosh r| ≤ W`.

The Fermi chart `Cylinder.point ℓ r θ` pulls the hyperbolic metric back to
`dr² + ℓ² cosh² r dθ²` (`Cylinder.poincare_pullback`). Through it, `SpinFermiDistance` gives
`d_{A_ℓ}(p, q) ≤ |r_p - r_q| + L(W)`. The result is the bound in the intrinsic quotient distance
(`physicalCylinderHeatKernel_intrinsic_gaussian`):

  `‖K_ℓ(t; p, q)‖ ≤ C(W,t)/(2π) · e^{L(W)²/(16t)} · e^{-d_{A_ℓ}(p,q)²/(32t)}`,

uniformly in `ℓ ≠ 0`. The Gaussian constant is `32`: Codex's `16` plus a factor `2` for the
angular slack. It is not the printed `4`. Both points must have bounded warp, which covers the
whole standard collar. This statement needs no h-kernel interface.
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

/-- **(4.14)-type bound for Codex's actual spin cylinder kernel**, in the intrinsic distance on
`A_ℓ` and uniformly in `ℓ ≠ 0`, on the bounded-warp region. -/
theorem physicalCylinderHeatKernel_intrinsic_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    {W : ℝ} (hW : 0 ≤ W) (p q : Degeneration.Spin.CylinderCoordinates)
    (hp : |Degeneration.Cylinder.warp ℓ p.1| ≤ W) (hq : |Degeneration.Cylinder.warp ℓ q.1| ≤ W) :
    ‖Degeneration.Spin.physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      Degeneration.Spin.cylinderMovingGaussianConstant W t / (2 * π) *
        Real.exp (warpShift W ^ 2 / (16 * t)) *
          Real.exp (-cylDist ℓ p.1 p.2 q.1 q.2 ^ 2 / (32 * t)) := by
  refine (Degeneration.Spin.physicalCylinderHeatKernel_moving_gaussian ℓ hℓ ht hW p q hp hq).trans ?_
  have h := exp_neg_sq_sub_le_cylDist (θ := (p.2 : ℝ)) (φ := (q.2 : ℝ)) ht hp hq
  have hC := Degeneration.Spin.cylinderMovingGaussianConstant_nonneg W ht
  have h2π : 0 < 2 * π := by positivity
  rw [div_le_iff₀ h2π]
  calc Degeneration.Spin.cylinderMovingGaussianConstant W t * Real.exp (-(q.1 - p.1) ^ 2 / (16 * t))
      ≤ Degeneration.Spin.cylinderMovingGaussianConstant W t *
          (Real.exp (warpShift W ^ 2 / (16 * t)) *
            Real.exp (-cylDist ℓ p.1 p.2 q.1 q.2 ^ 2 / (32 * t))) :=
        mul_le_mul_of_nonneg_left h hC
    _ = _ := by field_simp

end ArithCoh.Jorgenson.ModelHeat
