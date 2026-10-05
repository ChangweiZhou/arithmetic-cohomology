module
public import RequestProject.Parshin.K4Pencil.Gram
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder BigOperators
namespace ArithCoh.Parshin.K4Pencil
open ArithCoh.Parshin.Ramification

def collarGram (l : Fin 6 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :=
  ((cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ)*A)ᴴ *
    diagonal (fun i => ((2*Real.pi*l i:ℝ):ℂ)) * (cycleMatrix*A)

theorem collarGram_psd {l : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i)
    (A : Matrix (Fin 3) (Fin 3) ℂ) : (collarGram l A).PosSemidef := by
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  have hi := hl i
  exact ⟨by simp; positivity, by simp⟩

theorem collarGram_det (l : Fin 6 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (collarGram l A).det.re = (2*Real.pi)^3*Complex.normSq A.det*psi l := by
  unfold collarGram
  rw [K4_frame_factor]
  simp [psi,Complex.mul_re,Complex.mul_im,Complex.normSq]
  <;> ring

theorem collar_gram_bound {L : ℝ} (hL : 0 ≤ L) {l : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hl : ∀ i, L/2 ≤ l i) (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef) :
    (2*Real.pi)^3*L^3 ≤ (collarGram l A+E).det.re := by
  have hl0 : ∀ i, 0 ≤ l i := fun i => (by positivity : 0 ≤ L/2).trans (hl i)
  have hm := gram_det_mono (collarGram_psd hl0 A) hE
  rw [collarGram_det] at hm
  have hp := psi_half_bound hL hl
  have hp0 : 0 ≤ psi l := (by positivity : 0 ≤ 2*L^3).trans hp
  have h := mul_le_mul hA hp (by positivity) (by positivity : 0 ≤ Complex.normSq A.det)
  have hscale := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2*Real.pi)^3)
  nlinarith

theorem height_from_gram {n J h : ℝ} {l : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hn : 1 < n) (hl : ∀ i, Real.log n/2 ≤ l i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hh : h = 3*Real.log n-J-1/2*Real.log (collarGram l A+E).det.re) :
    h ≤ 3*Real.log n-3/2*Real.log (Real.log n)-3/2*Real.log (2*Real.pi)-J := by
  have hlog : 0 < Real.log n := Real.log_pos hn
  have hg := collar_gram_bound hlog.le hl hA hE
  have ht : 0 < (2*Real.pi)^3*(Real.log n)^3 := by positivity
  have hd := Real.log_le_log ht hg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hd
  norm_num at hd
  linarith
end ArithCoh.Parshin.K4Pencil
