import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_23 : ∀ i, uCount (blockIndex 23 i)=2 := by decide +kernel
theorem short_23 : ∀ i c, inW (span (blockIndex 23 i) c) → evenTail (span (blockIndex 23 i) c) := by decide +kernel
theorem small_23 : ∀ i b, smallCount (blockIndex 23 i) b ≤ 2 := by decide +kernel
theorem signature_23 : ∀ i, signature (blockIndex 23 i)=stamp (blockIndex 23 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
