import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_14 : ∀ i, uCount (blockIndex 14 i)=2 := by decide +kernel
theorem short_14 : ∀ i c, inW (span (blockIndex 14 i) c) → evenTail (span (blockIndex 14 i) c) := by decide +kernel
theorem small_14 : ∀ i b, smallCount (blockIndex 14 i) b ≤ 2 := by decide +kernel
theorem signature_14 : ∀ i, signature (blockIndex 14 i)=stamp (blockIndex 14 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
