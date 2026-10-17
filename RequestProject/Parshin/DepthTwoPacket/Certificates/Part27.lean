import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_27 : ∀ i, uCount (blockIndex 27 i)=2 := by decide +kernel
theorem short_27 : ∀ i c, inW (span (blockIndex 27 i) c) → evenTail (span (blockIndex 27 i) c) := by decide +kernel
theorem small_27 : ∀ i b, smallCount (blockIndex 27 i) b ≤ 2 := by decide +kernel
theorem signature_27 : ∀ i, signature (blockIndex 27 i)=stamp (blockIndex 27 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
