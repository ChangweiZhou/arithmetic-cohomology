import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part0
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part1
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part2
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part3
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part4
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part5
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part6
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part7
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part8
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part9
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part10
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part11
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part12
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part13
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part14
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part15
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part16
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part17
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part18
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part19
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part20
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part21
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part22
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part23
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part24
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part25
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part26
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part27
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part28
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part29
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part30
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part31
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part32
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part33
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part34
import RequestProject.Parshin.DepthTwoKZero.TransportChecks.Part35
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem generator_images (g : Gen) (p : Index) (r : Fin 3) : member (perm g p) (transform g (rows p r))=true := by
 rw [← reassemble p]
 generalize hb : block p=b
 fin_cases b
 · exact transport_0 (offset p) g r
 · exact transport_1 (offset p) g r
 · exact transport_2 (offset p) g r
 · exact transport_3 (offset p) g r
 · exact transport_4 (offset p) g r
 · exact transport_5 (offset p) g r
 · exact transport_6 (offset p) g r
 · exact transport_7 (offset p) g r
 · exact transport_8 (offset p) g r
 · exact transport_9 (offset p) g r
 · exact transport_10 (offset p) g r
 · exact transport_11 (offset p) g r
 · exact transport_12 (offset p) g r
 · exact transport_13 (offset p) g r
 · exact transport_14 (offset p) g r
 · exact transport_15 (offset p) g r
 · exact transport_16 (offset p) g r
 · exact transport_17 (offset p) g r
 · exact transport_18 (offset p) g r
 · exact transport_19 (offset p) g r
 · exact transport_20 (offset p) g r
 · exact transport_21 (offset p) g r
 · exact transport_22 (offset p) g r
 · exact transport_23 (offset p) g r
 · exact transport_24 (offset p) g r
 · exact transport_25 (offset p) g r
 · exact transport_26 (offset p) g r
 · exact transport_27 (offset p) g r
 · exact transport_28 (offset p) g r
 · exact transport_29 (offset p) g r
 · exact transport_30 (offset p) g r
 · exact transport_31 (offset p) g r
 · exact transport_32 (offset p) g r
 · exact transport_33 (offset p) g r
 · exact transport_34 (offset p) g r
 · exact transport_35 (offset p) g r
end ArithCoh.Parshin.DepthTwoKZero
