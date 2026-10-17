import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_15 : ∀ i, uCount (blockIndex 15 i)=2 := by decide +kernel
theorem short_15 : ∀ i c, inW (span (blockIndex 15 i) c) → evenTail (span (blockIndex 15 i) c) := by decide +kernel
theorem small_15 : ∀ i b, smallCount (blockIndex 15 i) b ≤ 2 := by decide +kernel
theorem signature_15 : ∀ i, signature (blockIndex 15 i)=stamp (blockIndex 15 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
