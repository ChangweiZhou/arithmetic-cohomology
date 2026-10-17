import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_10 : ∀ i, uCount (blockIndex 10 i)=2 := by decide +kernel
theorem short_10 : ∀ i c, inW (span (blockIndex 10 i) c) → evenTail (span (blockIndex 10 i) c) := by decide +kernel
theorem small_10 : ∀ i b, smallCount (blockIndex 10 i) b ≤ 2 := by decide +kernel
theorem signature_10 : ∀ i, signature (blockIndex 10 i)=stamp (blockIndex 10 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
