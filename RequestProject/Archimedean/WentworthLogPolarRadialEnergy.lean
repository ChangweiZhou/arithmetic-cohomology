module

public import RequestProject.Archimedean.WentworthLogPolarEnergy

set_option autoImplicit false

/-!
# The actual radial energy of a logarithmic collar

The inequalities refer to the derivative of an actual Cartesian field,
pulled back by the genuine logarithmic polar map. They are pointwise
consequences of the already proved conformal energy transformation.

They do not assert a weak trace theorem or convert the closed global
Dolbeault graph into a Sobolev space. Those are the next geometric gates.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- The literal longitudinal derivative is bounded by the Euclidean
Dirichlet energy with the exact conformal factor exp(2t). -/
theorem logPullback_radial_deriv_sq_le_energy
    {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dx (logPullback u) p ^ 2 ≤
      Real.exp (2 * p.1) * energy u (logPolar p) := by
  calc
    dx (logPullback u) p ^ 2 ≤ energy (logPullback u) p := by
      unfold energy
      exact le_add_of_nonneg_right (sq_nonneg (dy (logPullback u) p))
    _ = _ := energy_logPullback hu p

/-- The angular derivative has the same exact conformal bound. This
also fixes the real, rather than holomorphic, energy normalization. -/
theorem logPullback_angular_deriv_sq_le_energy
    {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dy (logPullback u) p ^ 2 ≤
      Real.exp (2 * p.1) * energy u (logPolar p) := by
  calc
    dy (logPullback u) p ^ 2 ≤ energy (logPullback u) p := by
      unfold energy
      exact le_add_of_nonneg_left (sq_nonneg (dx (logPullback u) p))
    _ = _ := energy_logPullback hu p

end ArithCoh.Archimedean.WentworthCollar
end
