import RequestProject.Parshin.DepthTwoKZero.FiniteFacts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem bounded_part_4 : ∀ a : Fin 25, ∀ b : Fin 125,
 let c := boundedCode ⟨4*25+a.val,by omega⟩ b
 0<norm (boundedVector c) → norm (boundedVector c)≤4 → primitiveParity (boundedVector c) → candidateDegree (boundedVector c) →
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by decide +kernel
end ArithCoh.Parshin.DepthTwoKZero
