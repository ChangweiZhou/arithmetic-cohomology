import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_30 : ∀ i, uCount (blockIndex 30 i)=2 := by decide +kernel
theorem short_30 : ∀ i c, inW (span (blockIndex 30 i) c) → evenTail (span (blockIndex 30 i) c) := by decide +kernel
theorem small_30 : ∀ i b, smallCount (blockIndex 30 i) b ≤ 2 := by decide +kernel
theorem signature_30 : ∀ i, signature (blockIndex 30 i)=stamp (blockIndex 30 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
