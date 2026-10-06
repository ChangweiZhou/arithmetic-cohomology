module
public import RequestProject.Parshin.ModuliChart.Discriminant
public import RequestProject.Parshin.ModuliChart.Comparison
public import RequestProject.Parshin.ModuliChart.GeometryChecks
public import RequestProject.Parshin.ModuliChart.Sieve
public import RequestProject.Parshin.ModuliChart.Frames
public import RequestProject.Parshin.ModuliChart.Dimension
set_option autoImplicit false
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace ArithCoh.Parshin.ModuliChart
open ArithCoh.Parshin ArithCoh.Parshin.Ramification ArithCoh.Parshin.K4Pencil

theorem log_four_ge_one : 1 ≤ Real.log (4:ℝ) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  linarith

theorem psi_log_nonnegative {T : Fin 6 → ℝ} (hT : ∀ i, Real.log 4 ≤ T i) :
    0 ≤ Real.log (psi T) := by
  have ht : ∀ i, 1 ≤ T i := fun i => log_four_ge_one.trans (hT i)
  have h := psi_mono (l := fun _ => 1) (by simp) ht
  rw [K4_equal_width] at h
  norm_num at h
  exact Real.log_nonneg (by linarith)

/-- The signed theorem is derived from actual frame scaling, collar positivity,
Noether, and boundary comparison. No intersection estimate is an input. -/
theorem moduli_signed {a0 r D r0 H J h e Δ δ c logg C : ℝ}
    (a : Fin 6 → ℝ) {T w : Fin 6 → ℝ} {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (h0 : 0 < a0) (ha : ∀ i, a i ≠ 0) (hr0 : 0 < r0) (hr : r0 ≤ |r|)
    (hH : H = Real.log a0) (hD : D = a0^21*(∏ i, a i)*r)
    (hcomparison : |Δ-Real.log (|D|)| ≤ c*logg+C)
    (hT : ∀ i, 0 < T i) (hw : ∀ i, T i/2 ≤ w i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hheight : h = 3*H-J-1/2*Real.log (collarGram w A+E).det.re)
    (hN : noether 3 h e Δ δ) :
    e ≤ 5/7*Δ-δ-12/7*(∑ i, Real.log |a i|)-6*Real.log (psi T)-12*J+
      12/7*c*logg+12/7*(C-Real.log r0)-6*Real.log (2*Real.pi)+12*Real.log 4 := by
  have hrr : r ≠ 0 := abs_pos.mp (hr0.trans_le hr)
  have hd := discriminant_log a h0 ha hrr hD
  rw [← hH] at hd
  have hl := Real.log_le_log hr0 hr
  have hlow : 21*H+(∑ i, Real.log |a i|)-c*logg-(C-Real.log r0) ≤ Δ := by
    have hc := (abs_le.mp hcomparison).1
    linarith
  exact signed_closing hN rfl (multiscale_height hT hw hA hE hheight) hlow

/-- Wilms's genus-three lower bound is used only here, after the signed term
has been retained in the preceding theorem. -/
theorem moduli_plain {e Δ δ J c logg CD : ℝ} {a T : Fin 6 → ℝ}
    (hs : e ≤ 5/7*Δ-δ-12/7*(∑ i, Real.log |a i|)-6*Real.log (psi T)-12*J+
      12/7*c*logg+12/7*CD-6*Real.log (2*Real.pi)+12*Real.log 4)
    (ha : ∀ i, 1 ≤ |a i|) (hT : ∀ i, Real.log 4 ≤ T i) (hJ : 0 ≤ J)
    (hWilms : -6*Real.log (2*Real.pi^4) < δ) :
    e ≤ 5/7*Δ+12/7*c*logg+
      (12/7*CD-6*Real.log (2*Real.pi)+12*Real.log 4+6*Real.log (2*Real.pi^4)) := by
  apply plain_closing hs
  · linarith
  · exact
    (Finset.sum_nonneg (fun i _ => Real.log_nonneg (ha i)))
  · exact psi_log_nonnegative hT
  · exact hJ
end ArithCoh.Parshin.ModuliChart
