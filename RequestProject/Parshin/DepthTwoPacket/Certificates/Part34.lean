import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_34 : ∀ i, uCount (blockIndex 34 i)=2 := by decide +kernel
theorem short_34 : ∀ i c, inW (span (blockIndex 34 i) c) → evenTail (span (blockIndex 34 i) c) := by decide +kernel
theorem small_34 : ∀ i b, smallCount (blockIndex 34 i) b ≤ 2 := by decide +kernel
theorem signature_34 : ∀ i, signature (blockIndex 34 i)=stamp (blockIndex 34 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
