import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_29 : ∀ i, uCount (blockIndex 29 i)=2 := by decide +kernel
theorem short_29 : ∀ i c, inW (span (blockIndex 29 i) c) → evenTail (span (blockIndex 29 i) c) := by decide +kernel
theorem small_29 : ∀ i b, smallCount (blockIndex 29 i) b ≤ 2 := by decide +kernel
theorem signature_29 : ∀ i, signature (blockIndex 29 i)=stamp (blockIndex 29 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
