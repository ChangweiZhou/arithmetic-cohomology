import RequestProject.Parshin.CorrelatedWedge.Scaling
import RequestProject.Parshin.UnitCentre.Algebra
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.StablePacketBridge

variable {R : Type*} [CommRing R]

/-- Coordinates of the plane power frame in the proposed stable frame.
The assertion that these are geometric algebra bases is deliberately separate. -/
def algebraFrame (r b s : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,b^2*(1-r),b^2*r;
     0,1,-(1-r),b^2*(1-r)-r;
     0,0,s*(1-r),s*r;
     0,0,0,s*(1-r)]

lemma algebra_frame_det (r b s : R) (hr : r^2-r+1=0) :
    (algebraFrame r b s).det = -r*s^2 := by
  have ht : (algebraFrame r b s).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [algebraFrame]
  rw [Matrix.det_of_upperTriangular ht]
  simp [algebraFrame,Fin.prod_univ_succ]
  linear_combination s^2 * hr

/-- The product of three actual four-dimensional coordinate determinants. -/
theorem packet_algebra_det (r s : R) (hr : r^2-r+1=0) :
    (algebraFrame r 0 s).det * (algebraFrame r 1 s).det *
      (algebraFrame r (1-r) s).det = s^6 := by
  simp only [algebra_frame_det _ _ _ hr]
  have hc : r^3 = -1 := by linear_combination (r+1)*hr
  calc
    -r*s^2*(-r*s^2)*(-r*s^2) = -(r^3)*s^6 := by ring
    _ = s^6 := by rw [hc]; ring

/-- Coordinates of the six plane quadratics in the stable bicanonical frame. -/
def quadraticFrame (r s : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,0,0,0;
     0,1,0,0,0,0;
     0,0,1,0,0,1-r;
     0,0,0,1,0,-(1-r);
     0,0,0,0,1,0;
     0,0,0,0,0,s*(1-r)]

lemma quadratic_frame_det (r s : R) :
    (quadraticFrame r s).det=s*(1-r) := by
  have ht : (quadraticFrame r s).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [quadraticFrame]
  rw [Matrix.det_of_upperTriangular ht]
  simp [quadraticFrame,Fin.prod_univ_succ]

/-- Actual maximal-minor ideal law, with primitivity as an explicit hypothesis. -/
theorem plane_content {m : ℕ} (E : Matrix (Fin m) (Fin 6) R)
    (r s : R) (hE : Petri_branch.rowMinorIdeal E=⊤) :
    Petri_branch.rowMinorIdeal (E*quadraticFrame r s)=Ideal.span {s*(1-r)} := by
  rw [Petri_branch.row_minor_ideal_mul,quadratic_frame_det,hE,Ideal.mul_top]

/-- The determinant law for an actual bilinear trace-Gram matrix.
Identifying G with the trace pairing of a stable algebra is a separate input. -/
theorem trace_gram_change (G : Matrix (Fin 4) (Fin 4) R)
    (r b s : R) (hr : r^2-r+1=0) :
    ((algebraFrame r b s).transpose * G * algebraFrame r b s).det =
      r^2*s^4*G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,algebra_frame_det _ _ _ hr]
  ring

/-- No cancellation of the plane quadratic determinant in the same row metric. -/
theorem complex_packet_norm {m : ℕ} (E : Matrix (Fin m) (Fin 6) ℂ)
    (r s : ℂ) (hu : ‖1-r‖=1) :
    CompactPlucker.packetNorm (E*quadraticFrame r s)=
      ‖s‖*CompactPlucker.packetNorm E := by
  rw [CorrelatedWedge.packet_norm_mul,quadratic_frame_det,norm_mul,hu,mul_one]

/-- The normalized correlated expression retains exactly one power of s. -/
theorem normalized_cost {m : ℕ} (E : Matrix (Fin m) (Fin 6) ℂ)
    (A : Matrix (Fin m) (Fin 3) ℂ) (r s : ℂ)
    (hu : ‖1-r‖=1) (hs : s ≠ 0) :
    CompactPlucker.packetNorm (E*quadraticFrame r s) /
        (‖s‖*CompactPlucker.packetNorm A^4) =
      CompactPlucker.packetNorm E / CompactPlucker.packetNorm A^4 := by
  rw [complex_packet_norm E r s hu]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hs)

end ArithCoh.Parshin.StablePacketBridge
