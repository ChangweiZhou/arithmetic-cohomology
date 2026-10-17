import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_1 : ∀ i, uCount (blockIndex 1 i)=2 := by decide +kernel
theorem short_1 : ∀ i c, inW (span (blockIndex 1 i) c) → evenTail (span (blockIndex 1 i) c) := by decide +kernel
theorem small_1 : ∀ i b, smallCount (blockIndex 1 i) b ≤ 2 := by decide +kernel
theorem signature_1 : ∀ i, signature (blockIndex 1 i)=stamp (blockIndex 1 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
