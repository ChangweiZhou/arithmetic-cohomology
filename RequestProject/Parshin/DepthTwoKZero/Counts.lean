import Mathlib.Data.Finset.Pairwise
import RequestProject.Parshin.DepthTwoKZero.Counts.Part0
import RequestProject.Parshin.DepthTwoKZero.Counts.Part1
import RequestProject.Parshin.DepthTwoKZero.Counts.Part2
import RequestProject.Parshin.DepthTwoKZero.Counts.Part3
import RequestProject.Parshin.DepthTwoKZero.Counts.Part4
import RequestProject.Parshin.DepthTwoKZero.Counts.Part5
import RequestProject.Parshin.DepthTwoKZero.Counts.Part6
import RequestProject.Parshin.DepthTwoKZero.Counts.Part7
import RequestProject.Parshin.DepthTwoKZero.Counts.Part8
import RequestProject.Parshin.DepthTwoKZero.Counts.Part9
import RequestProject.Parshin.DepthTwoKZero.Counts.Part10
import RequestProject.Parshin.DepthTwoKZero.Counts.Part11
import RequestProject.Parshin.DepthTwoKZero.Counts.Part12
import RequestProject.Parshin.DepthTwoKZero.Counts.Part13
import RequestProject.Parshin.DepthTwoKZero.Counts.Part14
import RequestProject.Parshin.DepthTwoKZero.Counts.Part15
import RequestProject.Parshin.DepthTwoKZero.Counts.Part16
import RequestProject.Parshin.DepthTwoKZero.Counts.Part17
import RequestProject.Parshin.DepthTwoKZero.Counts.Part18
import RequestProject.Parshin.DepthTwoKZero.Counts.Part19
import RequestProject.Parshin.DepthTwoKZero.Counts.Part20
import RequestProject.Parshin.DepthTwoKZero.Counts.Part21
import RequestProject.Parshin.DepthTwoKZero.Counts.Part22
import RequestProject.Parshin.DepthTwoKZero.Counts.Part23
import RequestProject.Parshin.DepthTwoKZero.Counts.Part24
import RequestProject.Parshin.DepthTwoKZero.Counts.Part25
import RequestProject.Parshin.DepthTwoKZero.Counts.Part26
import RequestProject.Parshin.DepthTwoKZero.Counts.Part27
import RequestProject.Parshin.DepthTwoKZero.Counts.Part28
import RequestProject.Parshin.DepthTwoKZero.Counts.Part29
import RequestProject.Parshin.DepthTwoKZero.Counts.Part30
import RequestProject.Parshin.DepthTwoKZero.Counts.Part31
import RequestProject.Parshin.DepthTwoKZero.Counts.Part32
import RequestProject.Parshin.DepthTwoKZero.Counts.Part33
import RequestProject.Parshin.DepthTwoKZero.Counts.Part34
import RequestProject.Parshin.DepthTwoKZero.Counts.Part35
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model
theorem lines_verified (p : Index) : principalLines p=recordedLines p := by
  rw [← reassemble p]
  generalize hb : block p=b
  fin_cases b
  · exact lines_0 (offset p)
  · exact lines_1 (offset p)
  · exact lines_2 (offset p)
  · exact lines_3 (offset p)
  · exact lines_4 (offset p)
  · exact lines_5 (offset p)
  · exact lines_6 (offset p)
  · exact lines_7 (offset p)
  · exact lines_8 (offset p)
  · exact lines_9 (offset p)
  · exact lines_10 (offset p)
  · exact lines_11 (offset p)
  · exact lines_12 (offset p)
  · exact lines_13 (offset p)
  · exact lines_14 (offset p)
  · exact lines_15 (offset p)
  · exact lines_16 (offset p)
  · exact lines_17 (offset p)
  · exact lines_18 (offset p)
  · exact lines_19 (offset p)
  · exact lines_20 (offset p)
  · exact lines_21 (offset p)
  · exact lines_22 (offset p)
  · exact lines_23 (offset p)
  · exact lines_24 (offset p)
  · exact lines_25 (offset p)
  · exact lines_26 (offset p)
  · exact lines_27 (offset p)
  · exact lines_28 (offset p)
  · exact lines_29 (offset p)
  · exact lines_30 (offset p)
  · exact lines_31 (offset p)
  · exact lines_32 (offset p)
  · exact lines_33 (offset p)
  · exact lines_34 (offset p)
  · exact lines_35 (offset p)
theorem recorded_line_counts : ∀ p, (recordedLines p).card=recordedCount p := by decide +kernel
theorem factors_verified (p : Index) : factorCount p=recordedCount p := by
 unfold factorCount; rw [lines_verified]; exact recorded_line_counts p
theorem directions_eq : ∀ p, (directionList p).toFinset=recordedLines p := by decide +kernel
theorem triple_orthogonality : ∀ p, (directionList p).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by decide +kernel
theorem recorded_orthogonal : ∀ p, (recordedLines p : Set Line).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by decide +kernel
theorem actual_orthogonal (p : Index) : (principalLines p : Set Line).Pairwise (fun l m =>
 intPair (basis l 0) (basis m 0)=0 ∧ intPair (basis l 0) (basis m 1)=0 ∧
 intPair (basis l 1) (basis m 0)=0 ∧ intPair (basis l 1) (basis m 1)=0) := by
 rw [lines_verified]; exact recorded_orthogonal p
theorem recorded_partition :
 (Finset.univ.filter (fun p => recordedCount p=0)).card=464 ∧
 (Finset.univ.filter (fun p => recordedCount p=1)).card=72 ∧
 (Finset.univ.filter (fun p => recordedCount p=3)).card=40 := by decide +kernel
theorem recorded_exhaustive : ∀ p, recordedCount p=0 ∨ recordedCount p=1 ∨ recordedCount p=3 := by decide +kernel
theorem actual_partition :
 (Finset.univ.filter (fun p => factorCount p=0)).card=464 ∧
 (Finset.univ.filter (fun p => factorCount p=1)).card=72 ∧
 (Finset.univ.filter (fun p => factorCount p=3)).card=40 := by simpa only [factors_verified] using recorded_partition
theorem explicit_no_principal : factorCount 0=0 := factors_verified 0
theorem explicit_bad_basis : rows (17:Index)=![![0,1,0,0,0,0],![0,0,1,0,0,2],![0,0,0,2,1,2]] := by decide +kernel
theorem explicit_bad_has_three : factorCount 17=3 := factors_verified 17
end ArithCoh.Parshin.DepthTwoKZero
