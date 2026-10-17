import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_17 : ∀ i, uCount (blockIndex 17 i)=2 := by decide +kernel
theorem short_17 : ∀ i c, inW (span (blockIndex 17 i) c) → evenTail (span (blockIndex 17 i) c) := by decide +kernel
theorem small_17 : ∀ i b, smallCount (blockIndex 17 i) b ≤ 2 := by decide +kernel
theorem signature_17 : ∀ i, signature (blockIndex 17 i)=stamp (blockIndex 17 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
