import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_24 : ∀ i, uCount (blockIndex 24 i)=2 := by decide +kernel
theorem short_24 : ∀ i c, inW (span (blockIndex 24 i) c) → evenTail (span (blockIndex 24 i) c) := by decide +kernel
theorem small_24 : ∀ i b, smallCount (blockIndex 24 i) b ≤ 2 := by decide +kernel
theorem signature_24 : ∀ i, signature (blockIndex 24 i)=stamp (blockIndex 24 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
