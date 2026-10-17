import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_16 : ∀ i, uCount (blockIndex 16 i)=2 := by decide +kernel
theorem short_16 : ∀ i c, inW (span (blockIndex 16 i) c) → evenTail (span (blockIndex 16 i) c) := by decide +kernel
theorem small_16 : ∀ i b, smallCount (blockIndex 16 i) b ≤ 2 := by decide +kernel
theorem signature_16 : ∀ i, signature (blockIndex 16 i)=stamp (blockIndex 16 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
