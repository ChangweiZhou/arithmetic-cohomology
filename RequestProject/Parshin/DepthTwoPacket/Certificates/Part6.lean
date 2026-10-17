import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_6 : ∀ i, uCount (blockIndex 6 i)=2 := by decide +kernel
theorem short_6 : ∀ i c, inW (span (blockIndex 6 i) c) → evenTail (span (blockIndex 6 i) c) := by decide +kernel
theorem small_6 : ∀ i b, smallCount (blockIndex 6 i) b ≤ 2 := by decide +kernel
theorem signature_6 : ∀ i, signature (blockIndex 6 i)=stamp (blockIndex 6 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
