import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_22 : ∀ i, uCount (blockIndex 22 i)=2 := by decide +kernel
theorem short_22 : ∀ i c, inW (span (blockIndex 22 i) c) → evenTail (span (blockIndex 22 i) c) := by decide +kernel
theorem small_22 : ∀ i b, smallCount (blockIndex 22 i) b ≤ 2 := by decide +kernel
theorem signature_22 : ∀ i, signature (blockIndex 22 i)=stamp (blockIndex 22 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
