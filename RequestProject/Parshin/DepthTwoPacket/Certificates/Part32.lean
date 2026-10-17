import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_32 : ∀ i, uCount (blockIndex 32 i)=2 := by decide +kernel
theorem short_32 : ∀ i c, inW (span (blockIndex 32 i) c) → evenTail (span (blockIndex 32 i) c) := by decide +kernel
theorem small_32 : ∀ i b, smallCount (blockIndex 32 i) b ≤ 2 := by decide +kernel
theorem signature_32 : ∀ i, signature (blockIndex 32 i)=stamp (blockIndex 32 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
