module
public import RequestProject.Parshin.CianiFullThickness.Rotation
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
variable {K : Type*} [Field K]

/-- Affine solutions of the homogeneous equation. Projective quotient schemes,
quotient degree and genus are not encoded by this point-set interface. -/
@[ext] structure EquationPoint (q a : K) where
  X : K
  Y : K
  Z : K
  onCurve : equation q a X Y Z = 0

private theorem rotation_ne_zero (ζ : K) (hζ : ζ^4 = -1) : ζ ≠ 0 := by
  intro h
  simp [h] at hζ

def rotateForward (q a ζ : K) (hζ : ζ^4 = -1)
    (p : EquationPoint (-q) (-a)) : EquationPoint q a where
  X := ζ*p.X
  Y := p.Y
  Z := p.Z/ζ
  onCurve := (equation_rotation q a p.X p.Y p.Z ζ hζ).trans p.onCurve

def rotateBackward (q a ζ : K) (hζ : ζ^4 = -1)
    (p : EquationPoint q a) : EquationPoint (-q) (-a) where
  X := p.X/ζ
  Y := p.Y
  Z := ζ*p.Z
  onCurve := by
    have hz := rotation_ne_zero ζ hζ
    have h := equation_rotation q a (p.X/ζ) p.Y (ζ*p.Z) ζ hζ
    have hx : ζ*(p.X/ζ) = p.X := by field_simp
    have hZ : (ζ*p.Z)/ζ = p.Z := by field_simp
    rw [hx,hZ] at h
    exact h.symm.trans p.onCurve

/-- The literal coordinate map and inverse on actual equation solutions. -/
def rotationEquiv (q a ζ : K) (hζ : ζ^4 = -1) :
    EquationPoint (-q) (-a) ≃ EquationPoint q a where
  toFun := rotateForward q a ζ hζ
  invFun := rotateBackward q a ζ hζ
  left_inv p := by
    have hz := rotation_ne_zero ζ hζ
    apply EquationPoint.ext <;> simp [rotateForward,rotateBackward,hz, mul_div_cancel₀]
  right_inv p := by
    have hz := rotation_ne_zero ζ hζ
    apply EquationPoint.ext <;> simp [rotateForward,rotateBackward,hz, mul_div_cancel₀]
end ArithCoh.Parshin.CianiFullThickness
