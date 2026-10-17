import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_2 : ∀ i, uCount (blockIndex 2 i)=2 := by decide +kernel
theorem short_2 : ∀ i c, inW (span (blockIndex 2 i) c) → evenTail (span (blockIndex 2 i) c) := by decide +kernel
theorem small_2 : ∀ i b, smallCount (blockIndex 2 i) b ≤ 2 := by decide +kernel
theorem signature_2 : ∀ i, signature (blockIndex 2 i)=stamp (blockIndex 2 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
