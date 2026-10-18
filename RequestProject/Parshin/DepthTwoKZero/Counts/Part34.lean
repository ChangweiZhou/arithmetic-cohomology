import RequestProject.Parshin.DepthTwoKZero.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem lines_34 : ∀ i, principalLines (blockIndex 34 i)=recordedLines (blockIndex 34 i) := by
 intro i; fin_cases i
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={16,38,53}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={19,34,56}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={25,38,44}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={28,34,47}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 3 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 2)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 2 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 2))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 2 else 4)))={34,38,59}
   rw [framed_lines_eq]
   decide +kernel
end ArithCoh.Parshin.DepthTwoKZero
