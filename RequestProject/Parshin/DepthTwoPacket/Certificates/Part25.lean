import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_25 : ∀ i, uCount (blockIndex 25 i)=2 := by decide +kernel
theorem short_25 : ∀ i c, inW (span (blockIndex 25 i) c) → evenTail (span (blockIndex 25 i) c) := by decide +kernel
theorem small_25 : ∀ i b, smallCount (blockIndex 25 i) b ≤ 2 := by decide +kernel
theorem signature_25 : ∀ i, signature (blockIndex 25 i)=stamp (blockIndex 25 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
