module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderModes
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Actual orthogonality of spin modes in the cylinder

The literal product inner integral factors into the original radial pairing
and the actual angular half-mode pairing. Thus distinct mode subspaces are
orthogonal in the genuine product-measure cylinder L² space. Their Hilbert
sum is constructed from this proved family; surjectivity is a separate step.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

theorem angularMode_pair_integral (m n : ℤ) :
    (∫ θ : AngularInterval, star (angularMode m (1 / 2) θ.val) *
      angularMode n (1 / 2) θ.val ∂angularMeasure) = if m = n then 1 else 0 := by
  calc
    _ = ⟪spinAngularBasis m, spinAngularBasis n⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_spinAngularBasis m, coeFn_spinAngularBasis n] with θ hm hn
      rw [hm, hn]
      simp only [RCLike.inner_apply, Complex.star_def, mul_comm]
    _ = _ := (orthonormal_iff_ite.mp spinAngularBasis_orthonormal) m n

theorem radial_inner_integral (f g : RadialL2) :
    ⟪f, g⟫_ℂ = ∫ r : ℝ, star (f r) * g r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by simp only [RCLike.inner_apply, Complex.star_def, mul_comm])

/-- Exact product pairing of the original separated spin coefficient functions. -/
theorem cylinderModeEmbedding_inner (m n : ℤ) (f g : RadialL2) :
    ⟪cylinderModeEmbedding m f, cylinderModeEmbedding n g⟫_ℂ =
      ⟪f, g⟫_ℂ * (if m = n then 1 else 0) := by
  calc
    _ = ∫ p : CylinderCoordinates,
        (star (f p.1) * g p.1) *
          (star (angularMode m (1 / 2) p.2.val) * angularMode n (1 / 2) p.2.val)
          ∂cylinderMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_cylinderModeEmbedding m f, coeFn_cylinderModeEmbedding n g] with p hm hn
      rw [hm, hn]
      simp only [RCLike.inner_apply, Complex.star_def, cylinderModeWeight, map_mul]
      ring
    _ = (∫ r : ℝ, star (f r) * g r) *
        (∫ θ : AngularInterval, star (angularMode m (1 / 2) θ.val) *
          angularMode n (1 / 2) θ.val ∂angularMeasure) := by
      simpa only [cylinderMeasure] using
        (integral_prod_mul (μ := (volume : Measure ℝ)) (ν := angularMeasure)
          (fun r : ℝ => star (f r) * g r)
          (fun θ : AngularInterval => star (angularMode m (1 / 2) θ.val) *
            angularMode n (1 / 2) θ.val))
    _ = _ := by rw [angularMode_pair_integral, ← radial_inner_integral]

theorem cylinderModeEmbedding_orthogonal {m n : ℤ} (hmn : m ≠ n) (f g : RadialL2) :
    ⟪cylinderModeEmbedding m f, cylinderModeEmbedding n g⟫_ℂ = 0 := by
  rw [cylinderModeEmbedding_inner, if_neg hmn, mul_zero]

theorem cylinderModeFamily_orthogonal :
    OrthogonalFamily ℂ (fun _ : ℤ => RadialL2) cylinderModeEmbedding := by
  intro m n hmn f g
  exact cylinderModeEmbedding_orthogonal hmn f g

/-- Synthesis in the actual cylinder Hilbert space from square-summable radial modes. -/
def cylinderModeSynthesis : lp (fun _ : ℤ => RadialL2) 2 →ₗᵢ[ℂ] CylinderL2 :=
  cylinderModeFamily_orthogonal.linearIsometry

theorem cylinderModeSynthesis_apply (f : lp (fun _ : ℤ => RadialL2) 2) :
    cylinderModeSynthesis f = ∑' n, cylinderModeEmbedding n (f n) :=
  cylinderModeFamily_orthogonal.linearIsometry_apply f

theorem cylinderModeSynthesis_hasSum (f : lp (fun _ : ℤ => RadialL2) 2) :
    HasSum (fun n => cylinderModeEmbedding n (f n)) (cylinderModeSynthesis f) :=
  cylinderModeFamily_orthogonal.hasSum_linearIsometry f

end ArithCoh.Jorgenson.Degeneration.Spin
