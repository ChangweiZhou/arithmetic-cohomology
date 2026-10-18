import RequestProject.Parshin.DepthTwoKZero.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem lines_20 : ∀ i, principalLines (blockIndex 20 i)=recordedLines (blockIndex 20 i) := by
 intro i; fin_cases i
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 3 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={29,33,41}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={30,32,41}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 3 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 3 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,40,42}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,39,43}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 1 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 3 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={31,41,62}
   rw [framed_lines_eq]
   decide +kernel
end ArithCoh.Parshin.DepthTwoKZero
