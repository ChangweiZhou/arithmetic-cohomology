import RequestProject.Parshin.StablePacketBridge.Lattice

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.StablePacketBridge
variable {R : Type*} [CommRing R]

def packetFrame (r s : R) : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) R :=
  Matrix.blockDiagonal (fun i : Fin 3 => algebraFrame r (![0,1,1-r] i) s)

lemma packet_frame_det (r s : R) (hr : r^2-r+1=0) :
    (packetFrame r s).det=s^6 := by
  rw [packetFrame,Matrix.det_blockDiagonal]
  simpa [Fin.prod_univ_succ,mul_assoc] using packet_algebra_det r s hr

/-- Actual twelve-dimensional bilinear determinant conversion. -/
theorem packet_trace_gram (G : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) R)
    (r s : R) (hr : r^2-r+1=0) :
    ((packetFrame r s).transpose*G*packetFrame r s).det=s^12*G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,packet_frame_det r s hr]
  ring

end ArithCoh.Parshin.StablePacketBridge
