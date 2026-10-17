import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_7 : ∀ i, uCount (blockIndex 7 i)=2 := by decide +kernel
theorem short_7 : ∀ i c, inW (span (blockIndex 7 i) c) → evenTail (span (blockIndex 7 i) c) := by decide +kernel
theorem small_7 : ∀ i b, smallCount (blockIndex 7 i) b ≤ 2 := by decide +kernel
theorem signature_7 : ∀ i, signature (blockIndex 7 i)=stamp (blockIndex 7 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
