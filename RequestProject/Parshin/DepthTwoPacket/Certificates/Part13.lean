import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_13 : ∀ i, uCount (blockIndex 13 i)=2 := by decide +kernel
theorem short_13 : ∀ i c, inW (span (blockIndex 13 i) c) → evenTail (span (blockIndex 13 i) c) := by decide +kernel
theorem small_13 : ∀ i b, smallCount (blockIndex 13 i) b ≤ 2 := by decide +kernel
theorem signature_13 : ∀ i, signature (blockIndex 13 i)=stamp (blockIndex 13 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
