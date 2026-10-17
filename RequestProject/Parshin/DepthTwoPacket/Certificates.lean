import RequestProject.Parshin.DepthTwoPacket.Certificates.Part0
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part1
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part2
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part3
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part4
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part5
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part6
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part7
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part8
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part9
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part10
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part11
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part12
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part13
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part14
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part15
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part16
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part17
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part18
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part19
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part20
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part21
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part22
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part23
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part24
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part25
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part26
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part27
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part28
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part29
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part30
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part31
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part32
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part33
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part34
import RequestProject.Parshin.DepthTwoPacket.Certificates.Part35
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem u_counts (p : Index) : uCount p=2 := by
  rw [← reassemble p]
  generalize hb : block p=b
  fin_cases b
  · exact u_count_0 (offset p)
  · exact u_count_1 (offset p)
  · exact u_count_2 (offset p)
  · exact u_count_3 (offset p)
  · exact u_count_4 (offset p)
  · exact u_count_5 (offset p)
  · exact u_count_6 (offset p)
  · exact u_count_7 (offset p)
  · exact u_count_8 (offset p)
  · exact u_count_9 (offset p)
  · exact u_count_10 (offset p)
  · exact u_count_11 (offset p)
  · exact u_count_12 (offset p)
  · exact u_count_13 (offset p)
  · exact u_count_14 (offset p)
  · exact u_count_15 (offset p)
  · exact u_count_16 (offset p)
  · exact u_count_17 (offset p)
  · exact u_count_18 (offset p)
  · exact u_count_19 (offset p)
  · exact u_count_20 (offset p)
  · exact u_count_21 (offset p)
  · exact u_count_22 (offset p)
  · exact u_count_23 (offset p)
  · exact u_count_24 (offset p)
  · exact u_count_25 (offset p)
  · exact u_count_26 (offset p)
  · exact u_count_27 (offset p)
  · exact u_count_28 (offset p)
  · exact u_count_29 (offset p)
  · exact u_count_30 (offset p)
  · exact u_count_31 (offset p)
  · exact u_count_32 (offset p)
  · exact u_count_33 (offset p)
  · exact u_count_34 (offset p)
  · exact u_count_35 (offset p)
theorem short_vectors (p : Index) : ∀ c, inW (span p c) → evenTail (span p c) := by
  rw [← reassemble p]
  generalize hb : block p=b
  fin_cases b
  · exact short_0 (offset p)
  · exact short_1 (offset p)
  · exact short_2 (offset p)
  · exact short_3 (offset p)
  · exact short_4 (offset p)
  · exact short_5 (offset p)
  · exact short_6 (offset p)
  · exact short_7 (offset p)
  · exact short_8 (offset p)
  · exact short_9 (offset p)
  · exact short_10 (offset p)
  · exact short_11 (offset p)
  · exact short_12 (offset p)
  · exact short_13 (offset p)
  · exact short_14 (offset p)
  · exact short_15 (offset p)
  · exact short_16 (offset p)
  · exact short_17 (offset p)
  · exact short_18 (offset p)
  · exact short_19 (offset p)
  · exact short_20 (offset p)
  · exact short_21 (offset p)
  · exact short_22 (offset p)
  · exact short_23 (offset p)
  · exact short_24 (offset p)
  · exact short_25 (offset p)
  · exact short_26 (offset p)
  · exact short_27 (offset p)
  · exact short_28 (offset p)
  · exact short_29 (offset p)
  · exact short_30 (offset p)
  · exact short_31 (offset p)
  · exact short_32 (offset p)
  · exact short_33 (offset p)
  · exact short_34 (offset p)
  · exact short_35 (offset p)
theorem small_counts (p : Index) : ∀ b, smallCount p b ≤ 2 := by
  rw [← reassemble p]
  generalize hb : block p=b
  fin_cases b
  · exact small_0 (offset p)
  · exact small_1 (offset p)
  · exact small_2 (offset p)
  · exact small_3 (offset p)
  · exact small_4 (offset p)
  · exact small_5 (offset p)
  · exact small_6 (offset p)
  · exact small_7 (offset p)
  · exact small_8 (offset p)
  · exact small_9 (offset p)
  · exact small_10 (offset p)
  · exact small_11 (offset p)
  · exact small_12 (offset p)
  · exact small_13 (offset p)
  · exact small_14 (offset p)
  · exact small_15 (offset p)
  · exact small_16 (offset p)
  · exact small_17 (offset p)
  · exact small_18 (offset p)
  · exact small_19 (offset p)
  · exact small_20 (offset p)
  · exact small_21 (offset p)
  · exact small_22 (offset p)
  · exact small_23 (offset p)
  · exact small_24 (offset p)
  · exact small_25 (offset p)
  · exact small_26 (offset p)
  · exact small_27 (offset p)
  · exact small_28 (offset p)
  · exact small_29 (offset p)
  · exact small_30 (offset p)
  · exact small_31 (offset p)
  · exact small_32 (offset p)
  · exact small_33 (offset p)
  · exact small_34 (offset p)
  · exact small_35 (offset p)
theorem signatures (p : Index) : signature p=stamp p := by
  rw [← reassemble p]
  generalize hb : block p=b
  fin_cases b
  · exact signature_0 (offset p)
  · exact signature_1 (offset p)
  · exact signature_2 (offset p)
  · exact signature_3 (offset p)
  · exact signature_4 (offset p)
  · exact signature_5 (offset p)
  · exact signature_6 (offset p)
  · exact signature_7 (offset p)
  · exact signature_8 (offset p)
  · exact signature_9 (offset p)
  · exact signature_10 (offset p)
  · exact signature_11 (offset p)
  · exact signature_12 (offset p)
  · exact signature_13 (offset p)
  · exact signature_14 (offset p)
  · exact signature_15 (offset p)
  · exact signature_16 (offset p)
  · exact signature_17 (offset p)
  · exact signature_18 (offset p)
  · exact signature_19 (offset p)
  · exact signature_20 (offset p)
  · exact signature_21 (offset p)
  · exact signature_22 (offset p)
  · exact signature_23 (offset p)
  · exact signature_24 (offset p)
  · exact signature_25 (offset p)
  · exact signature_26 (offset p)
  · exact signature_27 (offset p)
  · exact signature_28 (offset p)
  · exact signature_29 (offset p)
  · exact signature_30 (offset p)
  · exact signature_31 (offset p)
  · exact signature_32 (offset p)
  · exact signature_33 (offset p)
  · exact signature_34 (offset p)
  · exact signature_35 (offset p)
end ArithCoh.Parshin.DepthTwoPacket.Model
