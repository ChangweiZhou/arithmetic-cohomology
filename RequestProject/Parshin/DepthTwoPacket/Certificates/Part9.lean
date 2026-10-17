import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_9 : ∀ i, uCount (blockIndex 9 i)=2 := by decide +kernel
theorem short_9 : ∀ i c, inW (span (blockIndex 9 i) c) → evenTail (span (blockIndex 9 i) c) := by decide +kernel
theorem small_9 : ∀ i b, smallCount (blockIndex 9 i) b ≤ 2 := by decide +kernel
theorem signature_9 : ∀ i, signature (blockIndex 9 i)=stamp (blockIndex 9 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
