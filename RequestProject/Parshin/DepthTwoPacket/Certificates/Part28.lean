import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_28 : ∀ i, uCount (blockIndex 28 i)=2 := by decide +kernel
theorem short_28 : ∀ i c, inW (span (blockIndex 28 i) c) → evenTail (span (blockIndex 28 i) c) := by decide +kernel
theorem small_28 : ∀ i b, smallCount (blockIndex 28 i) b ≤ 2 := by decide +kernel
theorem signature_28 : ∀ i, signature (blockIndex 28 i)=stamp (blockIndex 28 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
