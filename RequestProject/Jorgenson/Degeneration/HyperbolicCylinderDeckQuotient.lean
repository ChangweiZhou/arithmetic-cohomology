module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderGlobalChart
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Actual hyperbolic dilations and the cylinder projection

The projection from the genuine upper half-plane onto ℝ × (ℝ/ℤ) is surjective.
Its fibres are exactly the orbits of z ↦ exp(ℓ) z, with an explicit integer witness.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

def hyperbolicDilation (ℓ t : ℝ) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(Real.exp (ℓ * t) : ℂ) * (z : ℂ), by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, add_zero]
      using mul_pos (Real.exp_pos (ℓ * t)) z.im_pos⟩

theorem hyperbolicDilation_point (ℓ t r θ : ℝ) :
    hyperbolicDilation ℓ t (point ℓ r θ) = point ℓ r (θ + t) := by
  apply UpperHalfPlane.ext
  exact (deck ℓ r θ t).symm

theorem hyperbolicDilation_coordinates {ℓ : ℝ} (hℓ : ℓ ≠ 0) (t : ℝ) (z : UpperHalfPlane) :
    hyperbolicDilation ℓ t z =
      point ℓ (radialCoordinate z) (angularCoordinate ℓ z + t) := by
  conv_lhs => rw [← point_coordinates hℓ z]
  exact hyperbolicDilation_point ℓ t _ _

def cylinderProjection (ℓ : ℝ) (z : UpperHalfPlane) : ℝ × AddCircle (1 : ℝ) :=
  (radialCoordinate z, (angularCoordinate ℓ z : AddCircle (1 : ℝ)))

theorem cylinderProjection_point {ℓ : ℝ} (hℓ : ℓ ≠ 0) (r θ : ℝ) :
    cylinderProjection ℓ (point ℓ r θ) = (r, (θ : AddCircle (1 : ℝ))) := by
  simp only [cylinderProjection, radialCoordinate_point, angularCoordinate_point hℓ]

theorem cylinderProjection_surjective {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    Function.Surjective (cylinderProjection ℓ) := by
  rintro ⟨r, θ⟩
  induction θ using Quotient.inductionOn with
  | h θ => exact ⟨point ℓ r θ, cylinderProjection_point hℓ r θ⟩

/-- Equal cylinder projections are exactly equal actual cyclic-dilation orbits. -/
theorem cylinderProjection_eq_iff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (z w : UpperHalfPlane) :
    cylinderProjection ℓ z = cylinderProjection ℓ w ↔
      ∃ n : ℤ, hyperbolicDilation ℓ n z = w := by
  constructor
  · intro he
    have hr : radialCoordinate z = radialCoordinate w := congrArg Prod.fst he
    have ha : (angularCoordinate ℓ z : AddCircle (1 : ℝ)) =
        (angularCoordinate ℓ w : AddCircle (1 : ℝ)) := congrArg Prod.snd he
    have hz : ((angularCoordinate ℓ w - angularCoordinate ℓ z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, ha, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    have hθ : angularCoordinate ℓ z + n = angularCoordinate ℓ w := by
      simpa only [zsmul_eq_mul, mul_one, add_comm] using (eq_sub_iff_add_eq.mp hn)
    refine ⟨n, ?_⟩
    rw [hyperbolicDilation_coordinates hℓ, hr, hθ, point_coordinates hℓ]
  · rintro ⟨n, rfl⟩
    rw [hyperbolicDilation_coordinates hℓ, cylinderProjection_point hℓ]
    apply Prod.ext
    · rfl
    · change (angularCoordinate ℓ z : AddCircle (1 : ℝ)) = ((angularCoordinate ℓ z + n : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add]
      have hn : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
        exact ⟨n, by simp only [zsmul_eq_mul, mul_one]⟩
      rw [hn, add_zero]

theorem cylinderProjection_continuous (ℓ : ℝ) : Continuous (cylinderProjection ℓ) :=
  radialCoordinate_continuous.prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (angularCoordinate_continuous ℓ))

end ArithCoh.Jorgenson.Degeneration.Cylinder
