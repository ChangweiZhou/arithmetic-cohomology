module

public import RequestProject.Jorgenson.Degeneration.SpinUnitaryConnection
public import RequestProject.Jorgenson.Degeneration.CollarFermiBridge

/-! # The spin connection in oriented collar coordinates

The sign of the radial coordinate matters for the complex orientation. Use
s(r)=collarCoordinate(a,-r), whose derivative is positive. In the unitary spin
frame the angular connection is then -i f′(r)/2 for f(r)=2πa cosh(r).
The coefficient is derived from the actual Hermitian Chern coefficient above.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- The collar coordinate with increasing logarithmic radius. -/
def orientedCoordinate (a r : ℝ) : ℝ := collarCoordinate a (-r)

theorem orientedCoordinate_mem {a : ℝ} (ha : 0 < a) (r : ℝ) :
    orientedCoordinate a r ∈ Set.Ioo (-Real.pi / a) 0 :=
  collarCoordinate_mem ha (-r)

theorem orientedCoordinate_deriv {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    HasDerivAt (orientedCoordinate a) (1 / (a * Real.cosh r)) r := by
  convert (collarCoordinate_deriv ha (-r)).comp r (hasDerivAt_neg r) using 1
  simp only [Real.cosh_neg]
  ring

theorem oriented_lam {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    Collar.lam a (orientedCoordinate a r) = a * Real.cosh r := by
  simpa [orientedCoordinate] using collar_lam_fermi ha (-r)

theorem oriented_frameMetric {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    logFrameMetric a (orientedCoordinate a r) = 1 / (a * Real.cosh r) := by
  rw [logFrameMetric, oriented_lam ha]

/-- The actual Chern coefficient after the oriented Fermi change of coordinate. -/
theorem chernCoefficient_fermi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    chernCoefficient a (orientedCoordinate a r) = -a * Real.sinh r / 2 := by
  have hm := orientedCoordinate_mem ha r
  have hc := (logFrameMetric_deriv ha.ne' (orientedCoordinate a r)).comp r
    (orientedCoordinate_deriv ha.ne' r)
  have hd : HasDerivAt (fun t => logFrameMetric a (orientedCoordinate a t))
      (-(a * Real.sinh r) / (a * Real.cosh r) ^ 2) r := by
    convert (((Real.hasDerivAt_cosh r).const_mul a).inv
      (mul_ne_zero ha.ne' (Real.cosh_pos r).ne')) using 1
    funext t
    simpa only [Pi.inv_apply, one_div] using oriented_frameMetric ha.ne' t
  have he := hc.unique hd
  have hcompat := chernCoefficient_metric_compatibility ha hm.2 hm.1
  rw [(logFrameMetric_deriv ha.ne' _).deriv, oriented_frameMetric ha.ne'] at hcompat
  have hcosh := (Real.cosh_pos r).ne'
  field_simp at he hcompat
  nlinarith

/-- In a unitary frame the remaining angular connection is -i f′/2. -/
theorem angular_connection_fermi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (2 * Real.pi * chernCoefficient a (orientedCoordinate a r) : ℂ) * Complex.I =
      -((deriv (warp (2 * Real.pi * a)) r / 2 : ℝ) : ℂ) * Complex.I := by
  rw [chernCoefficient_fermi ha, (warp_deriv _ r).deriv]
  push_cast
  ring

/-- The actual gauge-transformed connection evaluated on a Fermi tangent vector. -/
theorem unitaryConnection_fermi {a : ℝ} (ha : 0 < a) (r u v : ℝ) :
    unitaryConnection a (orientedCoordinate a r)
      (deriv (orientedCoordinate a) r * u) (2 * Real.pi * v) =
        -Complex.I * ((deriv (warp (2 * Real.pi * a)) r / 2 * v : ℝ) : ℂ) := by
  have hm := orientedCoordinate_mem ha r
  rw [unitaryConnection_eq ha hm.2 hm.1, chernCoefficient_fermi ha,
    (warp_deriv _ r).deriv]
  push_cast
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
