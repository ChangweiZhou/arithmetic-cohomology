import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_18 : ∀ i, uCount (blockIndex 18 i)=2 := by decide +kernel
theorem short_18 : ∀ i c, inW (span (blockIndex 18 i) c) → evenTail (span (blockIndex 18 i) c) := by decide +kernel
theorem small_18 : ∀ i b, smallCount (blockIndex 18 i) b ≤ 2 := by decide +kernel
theorem signature_18 : ∀ i, signature (blockIndex 18 i)=stamp (blockIndex 18 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
