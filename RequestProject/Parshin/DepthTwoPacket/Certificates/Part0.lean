import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_0 : ∀ i, uCount (blockIndex 0 i)=2 := by decide +kernel
theorem short_0 : ∀ i c, inW (span (blockIndex 0 i) c) → evenTail (span (blockIndex 0 i) c) := by decide +kernel
theorem small_0 : ∀ i b, smallCount (blockIndex 0 i) b ≤ 2 := by decide +kernel
theorem signature_0 : ∀ i, signature (blockIndex 0 i)=stamp (blockIndex 0 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
