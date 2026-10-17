import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_count_33 : ∀ i, uCount (blockIndex 33 i)=2 := by decide +kernel
theorem short_33 : ∀ i c, inW (span (blockIndex 33 i) c) → evenTail (span (blockIndex 33 i) c) := by decide +kernel
theorem small_33 : ∀ i b, smallCount (blockIndex 33 i) b ≤ 2 := by decide +kernel
theorem signature_33 : ∀ i, signature (blockIndex 33 i)=stamp (blockIndex 33 i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
