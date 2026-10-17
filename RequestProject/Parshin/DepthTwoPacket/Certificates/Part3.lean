import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_3 : ∀ i, uCount (blockIndex 3 i)=2 := by decide +kernel
theorem short_3 : ∀ i c, inW (span (blockIndex 3 i) c) → evenTail (span (blockIndex 3 i) c) := by decide +kernel
theorem small_3 : ∀ i b, smallCount (blockIndex 3 i) b ≤ 2 := by decide +kernel
theorem signature_3 : ∀ i, signature (blockIndex 3 i)=stamp (blockIndex 3 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
