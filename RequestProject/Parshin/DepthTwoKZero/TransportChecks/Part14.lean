import RequestProject.Parshin.DepthTwoKZero.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem transport_14 : ∀ i g r, member (perm g (blockIndex 14 i)) (transform g (rows (blockIndex 14 i) r))=true := by
 simp only [transform_direct,member_direct]
 decide +kernel
end ArithCoh.Parshin.DepthTwoKZero
