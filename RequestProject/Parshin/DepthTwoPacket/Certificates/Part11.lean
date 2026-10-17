import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_11 : ∀ i, uCount (blockIndex 11 i)=2 := by decide +kernel
theorem short_11 : ∀ i c, inW (span (blockIndex 11 i) c) → evenTail (span (blockIndex 11 i) c) := by decide +kernel
theorem small_11 : ∀ i b, smallCount (blockIndex 11 i) b ≤ 2 := by decide +kernel
theorem signature_11 : ∀ i, signature (blockIndex 11 i)=stamp (blockIndex 11 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
