import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_20 : ∀ i, uCount (blockIndex 20 i)=2 := by decide +kernel
theorem short_20 : ∀ i c, inW (span (blockIndex 20 i) c) → evenTail (span (blockIndex 20 i) c) := by decide +kernel
theorem small_20 : ∀ i b, smallCount (blockIndex 20 i) b ≤ 2 := by decide +kernel
theorem signature_20 : ∀ i, signature (blockIndex 20 i)=stamp (blockIndex 20 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
