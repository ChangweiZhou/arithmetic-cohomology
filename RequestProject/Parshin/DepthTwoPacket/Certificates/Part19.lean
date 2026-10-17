import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_19 : ∀ i, uCount (blockIndex 19 i)=2 := by decide +kernel
theorem short_19 : ∀ i c, inW (span (blockIndex 19 i) c) → evenTail (span (blockIndex 19 i) c) := by decide +kernel
theorem small_19 : ∀ i b, smallCount (blockIndex 19 i) b ≤ 2 := by decide +kernel
theorem signature_19 : ∀ i, signature (blockIndex 19 i)=stamp (blockIndex 19 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
