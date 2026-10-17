import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_12 : ∀ i, uCount (blockIndex 12 i)=2 := by decide +kernel
theorem short_12 : ∀ i c, inW (span (blockIndex 12 i) c) → evenTail (span (blockIndex 12 i) c) := by decide +kernel
theorem small_12 : ∀ i b, smallCount (blockIndex 12 i) b ≤ 2 := by decide +kernel
theorem signature_12 : ∀ i, signature (blockIndex 12 i)=stamp (blockIndex 12 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
