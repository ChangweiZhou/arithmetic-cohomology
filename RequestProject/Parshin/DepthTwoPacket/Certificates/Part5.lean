import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_5 : ∀ i, uCount (blockIndex 5 i)=2 := by decide +kernel
theorem short_5 : ∀ i c, inW (span (blockIndex 5 i) c) → evenTail (span (blockIndex 5 i) c) := by decide +kernel
theorem small_5 : ∀ i b, smallCount (blockIndex 5 i) b ≤ 2 := by decide +kernel
theorem signature_5 : ∀ i, signature (blockIndex 5 i)=stamp (blockIndex 5 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
