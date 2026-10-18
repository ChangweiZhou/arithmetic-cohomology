import RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part0
import RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part1
import RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part2
import RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part3
import RequestProject.Parshin.DepthTwoKZero.BoundedChecks.Part4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem bounded_complete_digits (a b : Fin 125) :
 let c := boundedCode a b
 0<norm (boundedVector c) → norm (boundedVector c)≤4 → primitiveParity (boundedVector c) → candidateDegree (boundedVector c) →
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by
 have hcases : a.val/25=0 ∨ a.val/25=1 ∨ a.val/25=2 ∨ a.val/25=3 ∨ a.val/25=4 := by omega
 rcases hcases with hq|hq|hq|hq|hq
 · have he : (⟨0*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_0 ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
 · have he : (⟨1*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_1 ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
 · have he : (⟨2*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_2 ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
 · have he : (⟨3*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_3 ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
 · have he : (⟨4*25+a.val%25,by omega⟩:Fin 125)=a := by apply Fin.ext; dsimp; omega
   simpa only [he] using bounded_part_4 ⟨a.val%25,Nat.mod_lt _ (by norm_num)⟩ b
theorem bounded_complete (c : Fin 15625) (h0 : 0<norm (boundedVector c))
 (h4 : norm (boundedVector c)≤4) (hp : primitiveParity (boundedVector c)) (hd : candidateDegree (boundedVector c)) :
 boundedVector c=rotate (locate c).2 (lineVector (locate c).1) := by
 have he : boundedCode ⟨c.val/125,by omega⟩ ⟨c.val%125,Nat.mod_lt _ (by norm_num)⟩=c := by
  apply Fin.ext; simp [boundedCode]; omega
 exact he ▸ bounded_complete_digits ⟨c.val/125,by omega⟩ ⟨c.val%125,Nat.mod_lt _ (by norm_num)⟩ (he.symm ▸ h0) (he.symm ▸ h4) (he.symm ▸ hp) (he.symm ▸ hd)
end ArithCoh.Parshin.DepthTwoKZero
