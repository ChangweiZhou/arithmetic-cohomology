import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_31 : ∀ i, uCount (blockIndex 31 i)=2 := by decide +kernel
theorem short_31 : ∀ i c, inW (span (blockIndex 31 i) c) → evenTail (span (blockIndex 31 i) c) := by decide +kernel
theorem small_31 : ∀ i b, smallCount (blockIndex 31 i) b ≤ 2 := by decide +kernel
theorem signature_31 : ∀ i, signature (blockIndex 31 i)=stamp (blockIndex 31 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
