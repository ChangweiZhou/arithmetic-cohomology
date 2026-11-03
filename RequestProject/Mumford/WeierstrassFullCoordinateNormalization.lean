module

public import RequestProject.Mumford.WeierstrassDiscriminant
public import Mathlib.Tactic.Ring

/-!
# CP1: full integral Weierstrass chart normalization

The existing Weierstrass fixture proves weighted scaling only. This
module also proves invariance under the actual x-translation and
y-shear/translation, including the b8 identity. No 2, 3, 4 or 1728
is inverted. The full admissible chart-change formula then gives

  Delta(reframe a u r s t) * u^12 = Delta(a).

The resulting principal fractional ideal and all finite-prime orders
are independent of the chart. This is a concrete genus-one
normalization needed by the geometric Mumford producer, NOT a proof
of global Mumford for arbitrary genus. Identifying the chart
differential with the original Hodge determinant remains open.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
noncomputable section
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Mumford

structure WeierstrassChart (R : Type*) where
  a1 : R
  a2 : R
  a3 : R
  a4 : R
  a6 : R

namespace WeierstrassChart

variable {R : Type*} [CommRing R]

def discr (a : WeierstrassChart R) : R :=
  weierstrassDelta a.a1 a.a2 a.a3 a.a4 a.a6

/-- Coefficient change induced by x = x' + r. -/
def xTranslate (a : WeierstrassChart R) (r : R) : WeierstrassChart R where
  a1 := a.a1
  a2 := a.a2 + 3 * r
  a3 := a.a3 + a.a1 * r
  a4 := a.a4 + 2 * a.a2 * r + 3 * r ^ 2
  a6 := a.a6 + a.a4 * r + a.a2 * r ^ 2 + r ^ 3

/-- Coefficient change induced by y = y' + s*x' + t. -/
def yTranslate (a : WeierstrassChart R) (s t : R) : WeierstrassChart R where
  a1 := a.a1 + 2 * s
  a2 := a.a2 - a.a1 * s - s ^ 2
  a3 := a.a3 + 2 * t
  a4 := a.a4 - a.a1 * t - a.a3 * s - 2 * s * t
  a6 := a.a6 - a.a3 * t - t ^ 2

def scale (a : WeierstrassChart R) (u : R) : WeierstrassChart R where
  a1 := u * a.a1
  a2 := u ^ 2 * a.a2
  a3 := u ^ 3 * a.a3
  a4 := u ^ 4 * a.a4
  a6 := u ^ 6 * a.a6

/-- Universal b-invariant identity over any commutative ring. -/
theorem b_relation (a : WeierstrassChart R) :
    weierstrassB2 a.a1 a.a2 * weierstrassB6 a.a3 a.a6 -
      weierstrassB4 a.a1 a.a3 a.a4 ^ 2 -
      4 * weierstrassB8 a.a1 a.a2 a.a3 a.a4 a.a6 = 0 := by
  unfold weierstrassB2 weierstrassB4 weierstrassB6 weierstrassB8
  ring

theorem yTranslate_b2 (a : WeierstrassChart R) (s t : R) :
    weierstrassB2 (yTranslate a s t).a1 (yTranslate a s t).a2 =
      weierstrassB2 a.a1 a.a2 := by
  simp only [yTranslate, weierstrassB2]
  ring

theorem yTranslate_b4 (a : WeierstrassChart R) (s t : R) :
    weierstrassB4 (yTranslate a s t).a1 (yTranslate a s t).a3
      (yTranslate a s t).a4 = weierstrassB4 a.a1 a.a3 a.a4 := by
  simp only [yTranslate, weierstrassB4]
  ring

theorem yTranslate_b6 (a : WeierstrassChart R) (s t : R) :
    weierstrassB6 (yTranslate a s t).a3 (yTranslate a s t).a6 =
      weierstrassB6 a.a3 a.a6 := by
  simp only [yTranslate, weierstrassB6]
  ring

theorem yTranslate_b8 (a : WeierstrassChart R) (s t : R) :
    weierstrassB8 (yTranslate a s t).a1 (yTranslate a s t).a2
      (yTranslate a s t).a3 (yTranslate a s t).a4 (yTranslate a s t).a6 =
        weierstrassB8 a.a1 a.a2 a.a3 a.a4 a.a6 := by
  simp only [yTranslate, weierstrassB8]
  ring

/-- The y-shear and translation preserve the discriminant integrally. -/
theorem discr_yTranslate (a : WeierstrassChart R) (s t : R) :
    discr (yTranslate a s t) = discr a := by
  unfold discr weierstrassDelta
  simp_rw [yTranslate_b2, yTranslate_b4, yTranslate_b6, yTranslate_b8]

theorem xTranslate_b2 (a : WeierstrassChart R) (r : R) :
    weierstrassB2 (xTranslate a r).a1 (xTranslate a r).a2 =
      weierstrassB2 a.a1 a.a2 + 12 * r := by
  simp only [xTranslate, weierstrassB2]
  ring

theorem xTranslate_b4 (a : WeierstrassChart R) (r : R) :
    weierstrassB4 (xTranslate a r).a1 (xTranslate a r).a3
      (xTranslate a r).a4 =
      weierstrassB4 a.a1 a.a3 a.a4 +
        r * weierstrassB2 a.a1 a.a2 + 6 * r ^ 2 := by
  simp only [xTranslate, weierstrassB2, weierstrassB4]
  ring

theorem xTranslate_b6 (a : WeierstrassChart R) (r : R) :
    weierstrassB6 (xTranslate a r).a3 (xTranslate a r).a6 =
      weierstrassB6 a.a3 a.a6 +
        2 * r * weierstrassB4 a.a1 a.a3 a.a4 +
        r ^ 2 * weierstrassB2 a.a1 a.a2 + 4 * r ^ 3 := by
  simp only [xTranslate, weierstrassB2, weierstrassB4, weierstrassB6]
  ring

theorem xTranslate_b8 (a : WeierstrassChart R) (r : R) :
    weierstrassB8 (xTranslate a r).a1 (xTranslate a r).a2
      (xTranslate a r).a3 (xTranslate a r).a4 (xTranslate a r).a6 =
      weierstrassB8 a.a1 a.a2 a.a3 a.a4 a.a6 +
        3 * r * weierstrassB6 a.a3 a.a6 +
        3 * r ^ 2 * weierstrassB4 a.a1 a.a3 a.a4 +
        r ^ 3 * weierstrassB2 a.a1 a.a2 + 3 * r ^ 4 := by
  simp only [xTranslate, weierstrassB2, weierstrassB4,
    weierstrassB6, weierstrassB8]
  ring

/-- Polynomial shift formula. The only error term is the actual
b-relation, hence is identically zero for Weierstrass coefficients. -/
private theorem shifted_b_discriminant (b2 b4 b6 b8 r : R) :
    -((b2 + 12 * r) ^ 2 *
        (b8 + 3 * r * b6 + 3 * r ^ 2 * b4 + r ^ 3 * b2 + 3 * r ^ 4)) -
      8 * (b4 + r * b2 + 6 * r ^ 2) ^ 3 -
      27 * (b6 + 2 * r * b4 + r ^ 2 * b2 + 4 * r ^ 3) ^ 2 +
      9 * (b2 + 12 * r) * (b4 + r * b2 + 6 * r ^ 2) *
        (b6 + 2 * r * b4 + r ^ 2 * b2 + 4 * r ^ 3) =
    -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 +
      9 * b2 * b4 * b6 +
        6 * r * (b2 + 6 * r) * (b2 * b6 - b4 ^ 2 - 4 * b8) := by
  ring

/-- The x-translation is an exact integral discriminant invariance,
including residue characteristic 2 and 3. -/
theorem discr_xTranslate (a : WeierstrassChart R) (r : R) :
    discr (xTranslate a r) = discr a := by
  unfold discr weierstrassDelta
  simp_rw [xTranslate_b2, xTranslate_b4, xTranslate_b6, xTranslate_b8]
  rw [shifted_b_discriminant]
  rw [b_relation]
  ring

theorem discr_scale (a : WeierstrassChart R) (u : R) :
    discr (scale a u) = u ^ 12 * discr a := by
  exact weierstrassDelta_weight12 a.a1 a.a2 a.a3 a.a4 a.a6 u

/-- Actual admissible coordinates:
x = u^2*x' + r, y = u^3*y' + u^2*s*x' + t. -/
def reframe (a : WeierstrassChart R) (u : Rˣ) (r s t : R) :
    WeierstrassChart R :=
  scale (yTranslate (xTranslate a r) s t) (u⁻¹ : Rˣ)

/-- The ordinary five chart-change formulas, not just the
discriminant covariance asserted as a separate hypothesis. -/
theorem reframe_coefficients (a : WeierstrassChart R) (u : Rˣ)
    (r s t : R) :
    (reframe a u r s t).a1 = (u⁻¹ : Rˣ) * (a.a1 + 2 * s) ∧
    (reframe a u r s t).a2 = ((u⁻¹ : Rˣ) : R) ^ 2 *
      (a.a2 + 3 * r - a.a1 * s - s ^ 2) ∧
    (reframe a u r s t).a3 = ((u⁻¹ : Rˣ) : R) ^ 3 *
      (a.a3 + a.a1 * r + 2 * t) ∧
    (reframe a u r s t).a4 = ((u⁻¹ : Rˣ) : R) ^ 4 *
      (a.a4 + 2 * a.a2 * r + 3 * r ^ 2 -
        a.a1 * (t + r * s) - a.a3 * s - 2 * s * t) ∧
    (reframe a u r s t).a6 = ((u⁻¹ : Rˣ) : R) ^ 6 *
      (a.a6 + a.a4 * r + a.a2 * r ^ 2 + r ^ 3 -
        (a.a3 + a.a1 * r) * t - t ^ 2) := by
  dsimp [reframe, scale, yTranslate, xTranslate]
  constructor
  · rfl
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

/-- The original vertical Jacobian coefficient of the generalized
Weierstrass equation. The invariant differential on a smooth chart is
dx divided by this expression. -/
def verticalJacobian (a : WeierstrassChart R) (x y : R) : R :=
  2 * y + a.a1 * x + a.a3

/-- The denominator of the actual invariant differential transforms
with weight three under a FULL admissible Weierstrass change. Combined
with d(u²x'+r)=u² dx', this fixes the expected Hodge-frame weight u.
The actual Kähler differential comparison is still a geometric input. -/
theorem verticalJacobian_reframe (a : WeierstrassChart R) (u : Rˣ)
    (r s t x y : R) :
    verticalJacobian a ((u : R) ^ 2 * x + r)
      ((u : R) ^ 3 * y + (u : R) ^ 2 * s * x + t) =
    (u : R) ^ 3 * verticalJacobian (reframe a u r s t) x y := by
  rcases reframe_coefficients a u r s t with ⟨h1, _, h3, _, _⟩
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
  have hpow1 :
      (u : R) ^ 3 * ((u⁻¹ : Rˣ) : R) = (u : R) ^ 2 := by
    calc
      (u : R) ^ 3 * ((u⁻¹ : Rˣ) : R) =
          (u : R) ^ 2 * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
      _ = (u : R) ^ 2 := by rw [hu, mul_one]
  have hpow3 :
      (u : R) ^ 3 * (((u⁻¹ : Rˣ) : R) ^ 3) = 1 := by
    rw [← mul_pow, hu, one_pow]
  calc
    verticalJacobian a ((u : R) ^ 2 * x + r)
      ((u : R) ^ 3 * y + (u : R) ^ 2 * s * x + t) =
        2 * (u : R) ^ 3 * y +
          (u : R) ^ 2 * (a.a1 + 2 * s) * x +
          (a.a3 + a.a1 * r + 2 * t) := by
            unfold verticalJacobian
            ring
    _ = 2 * (u : R) ^ 3 * y +
          ((u : R) ^ 3 * ((u⁻¹ : Rˣ) : R)) *
            (a.a1 + 2 * s) * x +
          ((u : R) ^ 3 * (((u⁻¹ : Rˣ) : R) ^ 3)) *
            (a.a3 + a.a1 * r + 2 * t) := by
            rw [hpow1, hpow3]
            ring
    _ = (u : R) ^ 3 * verticalJacobian (reframe a u r s t) x y := by
      unfold verticalJacobian
      rw [h1, h3]
      ring

/-- Full coordinate covariance before clearing the unit denominator. -/
theorem discr_reframe_covariant (a : WeierstrassChart R) (u : Rˣ)
    (r s t : R) :
    discr (reframe a u r s t) =
      (((u⁻¹ : Rˣ) : R) ^ 12) * discr a := by
  simp only [reframe, discr_scale, discr_yTranslate, discr_xTranslate]

/-- Exact integral weight-12 descent relation. -/
theorem discr_reframe (a : WeierstrassChart R) (u : Rˣ)
    (r s t : R) :
    discr (reframe a u r s t) * (u : R) ^ 12 = discr a := by
  have hu : (((u⁻¹ : Rˣ) : R) ^ 12) * (u : R) ^ 12 = 1 := by
    rw [← mul_pow]
    simp
  rw [discr_reframe_covariant]
  calc
    (((u⁻¹ : Rˣ) : R) ^ 12 * discr a) * (u : R) ^ 12 =
        (((u⁻¹ : Rˣ) : R) ^ 12 * (u : R) ^ 12) * discr a := by ring
    _ = discr a := by rw [hu, one_mul]

/-- Successive changes satisfy the discriminant descent cocycle. -/
theorem discr_reframe_twice (a : WeierstrassChart R)
    (u v : Rˣ) (r s t r' s' t' : R) :
    discr (reframe (reframe a u r s t) v r' s' t') *
        ((u * v : Rˣ) : R) ^ 12 = discr a := by
  rw [Units.val_mul, mul_pow]
  calc
    discr (reframe (reframe a u r s t) v r' s' t') *
        ((u : R) ^ 12 * (v : R) ^ 12) =
        (discr (reframe (reframe a u r s t) v r' s' t') *
          (v : R) ^ 12) * (u : R) ^ 12 := by ring
    _ = discr (reframe a u r s t) * (u : R) ^ 12 := by
      rw [discr_reframe (reframe a u r s t) v r' s' t']
    _ = discr a := discr_reframe a u r s t

section HodgeTensorSection

variable {K : Type*} [Field K] [Algebra R K]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- All twelve copies of the SAME actual ambient generic-fibre vector
scale together with weight twelve. This is proved by the multilinear
tensor constructor, not stipulated as a new Hodge-line map. -/
theorem tprod_unit_frame (u : Rˣ) (omega : V) :
    PiTensorProduct.tprod K
      (fun _ : Fin 12 => algebraMap R K (u : R) • omega) =
    (algebraMap R K (u : R)) ^ 12 •
      PiTensorProduct.tprod K (fun _ : Fin 12 => omega) := by
  have h := (PiTensorProduct.tprod K :
      MultilinearMap K (fun _ : Fin 12 => V)
        (⨂[K] (_ : Fin 12), V)).map_smul_univ
      (fun _ : Fin 12 => algebraMap R K (u : R))
      (fun _ : Fin 12 => omega)
  simpa [Finset.prod_const] using h

/-- Genuine element-level equality of the discriminant sections under
the full chart change, in the original 12-fold tensor of the ambient
generic-fibre module. The Hodge differential itself must be shown to
transform by u on the original curve; no geometric Hodge
identification is smuggled into this theorem. -/
theorem discr_twelve_tensor_section_invariant
    (a : WeierstrassChart R) (u : Rˣ) (r s t : R) (omega : V) :
    algebraMap R K (discr (reframe a u r s t)) •
      PiTensorProduct.tprod K
        (fun _ : Fin 12 => algebraMap R K (u : R) • omega) =
    algebraMap R K (discr a) •
      PiTensorProduct.tprod K (fun _ : Fin 12 => omega) := by
  rw [tprod_unit_frame, smul_smul, ← map_pow, ← map_mul, discr_reframe]

end HodgeTensorSection

section ArithmeticOrders

variable [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The actual principal fractional ideal of the discriminant is
unchanged by every admissible integral Weierstrass chart change. -/
theorem discr_reframe_principalIdeal (a : WeierstrassChart R) (u : Rˣ)
    (r s t : R) :
    FractionalIdeal.spanSingleton R⁰
      (algebraMap R K (discr (reframe a u r s t))) =
    FractionalIdeal.spanSingleton R⁰ (algebraMap R K (discr a)) := by
  rw [discr_reframe_covariant, map_mul, map_pow,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_pow]
  rw [spanSingleton_algebraMap_unit (u⁻¹)]
  simp

/-- All finite orders are invariant, even where the discriminant
vanishes. No equality of abstract Picard classes is substituted. -/
theorem discr_reframe_localOrder (a : WeierstrassChart R) (u : Rˣ)
    (r s t : R) (v : IsDedekindDomain.HeightOneSpectrum R) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰
        (algebraMap R K (discr (reframe a u r s t)))) =
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K (discr a))) := by
  rw [discr_reframe_principalIdeal (K := K) a u r s t]

end ArithmeticOrders
end WeierstrassChart
end ArithCoh.Mumford
