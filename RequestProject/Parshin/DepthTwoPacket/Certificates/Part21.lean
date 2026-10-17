import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_21 : ∀ i, uCount (blockIndex 21 i)=2 := by decide +kernel
theorem short_21 : ∀ i c, inW (span (blockIndex 21 i) c) → evenTail (span (blockIndex 21 i) c) := by decide +kernel
theorem small_21 : ∀ i b, smallCount (blockIndex 21 i) b ≤ 2 := by decide +kernel
theorem signature_21 : ∀ i, signature (blockIndex 21 i)=stamp (blockIndex 21 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
