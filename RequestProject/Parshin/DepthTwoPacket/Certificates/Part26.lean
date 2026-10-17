import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_26 : ∀ i, uCount (blockIndex 26 i)=2 := by decide +kernel
theorem short_26 : ∀ i c, inW (span (blockIndex 26 i) c) → evenTail (span (blockIndex 26 i) c) := by decide +kernel
theorem small_26 : ∀ i b, smallCount (blockIndex 26 i) b ≤ 2 := by decide +kernel
theorem signature_26 : ∀ i, signature (blockIndex 26 i)=stamp (blockIndex 26 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
