import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_4 : ∀ i, uCount (blockIndex 4 i)=2 := by decide +kernel
theorem short_4 : ∀ i c, inW (span (blockIndex 4 i) c) → evenTail (span (blockIndex 4 i) c) := by decide +kernel
theorem small_4 : ∀ i b, smallCount (blockIndex 4 i) b ≤ 2 := by decide +kernel
theorem signature_4 : ∀ i, signature (blockIndex 4 i)=stamp (blockIndex 4 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
