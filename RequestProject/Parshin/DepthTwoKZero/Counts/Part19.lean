import RequestProject.Parshin.DepthTwoKZero.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem lines_19 : ∀ i, principalLines (blockIndex 19 i)=recordedLines (blockIndex 19 i) := by
 intro i; fin_cases i
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,49,51}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,48,52}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 2 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 1 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 2 else 3)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={21,23,50}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={20,24,50}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 0)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 2 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 0 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))=∅
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 0 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={62}
   rw [framed_lines_eq]
   decide +kernel
 · change framedLines (fun i => (if i.val<1 then (fun i => (if i.val<3 then (if i.val<1 then 1 else (if i.val<2 then 0 else 0)) else (if i.val<4 then 0 else (if i.val<5 then 3 else 2)))) else (if i.val<2 then (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 1 else 0)) else (if i.val<4 then 2 else (if i.val<5 then 2 else 1)))) else (fun i => (if i.val<3 then (if i.val<1 then 0 else (if i.val<2 then 0 else 1)) else (if i.val<4 then 0 else (if i.val<5 then 2 else 0))))))) (fun i => (if i.val<1 then 0 else (if i.val<2 then 1 else 2)))={22,50,62}
   rw [framed_lines_eq]
   decide +kernel
end ArithCoh.Parshin.DepthTwoKZero
