import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_35 : ∀ i, uCount (blockIndex 35 i)=2 := by decide +kernel
theorem short_35 : ∀ i c, inW (span (blockIndex 35 i) c) → evenTail (span (blockIndex 35 i) c) := by decide +kernel
theorem small_35 : ∀ i b, smallCount (blockIndex 35 i) b ≤ 2 := by decide +kernel
theorem signature_35 : ∀ i, signature (blockIndex 35 i)=stamp (blockIndex 35 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
