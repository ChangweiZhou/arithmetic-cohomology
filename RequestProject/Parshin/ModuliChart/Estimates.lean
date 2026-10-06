module
public import RequestProject.Parshin.K4Pencil.Height
set_option autoImplicit false
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder BigOperators
namespace ArithCoh.Parshin.ModuliChart
open ArithCoh.Parshin ArithCoh.Parshin.Ramification ArithCoh.Parshin.K4Pencil

theorem psi_scale (T : Fin 6 → ℝ) (c : ℝ) : psi (fun i => c*T i) = c^3*psi T := by
  unfold psi; ring

theorem independent_widths {T w : Fin 6 → ℝ} (hT : ∀ i, 0 ≤ T i)
    (hw : ∀ i, T i/2 ≤ w i) : psi T/8 ≤ psi w := by
  have h := psi_mono (l := fun i => T i/2) (by intro i; have hi := hT i; positivity) hw
  have hs : psi (fun i => T i/2) = psi T/8 := by
    have hs := psi_scale T (1/2)
    have he : (fun i => (1/2:ℝ)*T i) = (fun i => T i/2) := by ext i; ring
    rw [he] at hs
    norm_num at hs
    convert hs using 1 <;> ring
  rwa [hs] at h

theorem widths_from_bounded_errors {T w : Fin 6 → ℝ} {C : ℝ}
    (hT : ∀ i, 2*C ≤ T i) (hw : ∀ i, |w i-T i| ≤ C) :
    ∀ i, T i/2 ≤ w i := by
  intro i; have h := (abs_le.mp (hw i)).1; have ht := hT i; linarith

theorem multiscale_gram {T w : Fin 6 → ℝ} {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : ∀ i, 0 ≤ T i) (hw : ∀ i, T i/2 ≤ w i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef) :
    (2*Real.pi)^3/16*psi T ≤ (collarGram w A+E).det.re := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (div_nonneg (hT i) (by norm_num)).trans (hw i)
  have hm := gram_det_mono (collarGram_psd hw0 A) hE
  rw [collarGram_det] at hm
  have hp := independent_widths hT hw
  have hp0 : 0 ≤ psi T := by
    have h := psi_mono (l := fun _ => 0) (by simp) hT
    simpa [psi] using h
  have hh := mul_le_mul hA hp (by positivity : 0 ≤ psi T/8) (by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2*Real.pi)^3)
  nlinarith

theorem multiscale_height {H J h : ℝ} {T w : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hT : ∀ i, 0 < T i) (hw : ∀ i, T i/2 ≤ w i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hh : h = 3*H-J-1/2*Real.log (collarGram w A+E).det.re) :
    h ≤ 3*H-1/2*Real.log (psi T)-3/2*Real.log (2*Real.pi)+Real.log 4-J := by
  have hp := psi_positive T hT
  have hg := multiscale_gram (fun i => (hT i).le) hw hA hE
  have hl := Real.log_le_log (by positivity : 0 < (2*Real.pi)^3/16*psi T) hg
  rw [Real.log_mul (by positivity) (ne_of_gt hp),Real.log_div (by positivity) (by norm_num),Real.log_pow] at hl
  have h16 : Real.log (16:ℝ) = 2*Real.log 4 := by
    have h : (16:ℝ) = 4^2 := by norm_num
    rw [h,Real.log_pow]; norm_num
  rw [h16] at hl
  norm_num at hl
  linarith

theorem signed_closing {H A J h e Δ δ Q L K c logg CD : ℝ}
    (hN : noether 3 h e Δ δ) (hL : L = Real.log (2*Real.pi))
    (hh : h ≤ 3*H-1/2*Q-3/2*L+K-J)
    (hD : 21*H+A-c*logg-CD ≤ Δ) :
    e ≤ 5/7*Δ-δ-12/7*A-6*Q-12*J+12/7*c*logg+12/7*CD-6*L+12*K := by
  unfold noether at hN
  norm_num at hN
  rw [← hL] at hN
  nlinarith

theorem plain_closing {e Δ δ A Q J c logg CD L K W : ℝ}
    (hs : e ≤ 5/7*Δ-δ-12/7*A-6*Q-12*J+12/7*c*logg+12/7*CD-6*L+12*K)
    (hδ : -W ≤ δ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hJ : 0 ≤ J) :
    e ≤ 5/7*Δ+12/7*c*logg+(12/7*CD-6*L+12*K+W) := by linarith

theorem bounded_gcd {e Δ c g G K : ℝ} (hc : 0 ≤ c) (hg : 0 < g)
    (hG : g ≤ G) (he : e ≤ 5/7*Δ+12/7*c*Real.log g+K) :
    e ≤ 5/7*Δ+12/7*c*Real.log G+K := by
  have hl := Real.log_le_log hg hG
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 12/7*c)
  nlinarith

theorem compact_closing {H h e Δ δ c logg C1 C2 W : ℝ}
    (hN : noether 3 h e Δ δ) (hh : h ≤ 3*H+C2)
    (hD : 27*H-c*logg-C1 ≤ Δ) (hδ : -W ≤ δ) :
    e ≤ 1/3*Δ+4/3*c*logg+4/3*C1+12*C2+W+12*Real.log (2*Real.pi) := by
  unfold noether at hN; norm_num at hN; nlinarith

theorem proximity_budget {H : ℝ} (a : Fin 6 → ℤ)
    (hT : ∀ i, 1 ≤ |(a i:ℝ)|) :
    (∑ i : Fin 6, (H-Real.log |(a i:ℝ)|)) ≤ 6*H := by
  have hlog : 0 ≤ ∑ i : Fin 6, Real.log |(a i:ℝ)| :=
    Finset.sum_nonneg (fun i _ => Real.log_nonneg (hT i))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num at *
  linarith

theorem cone_proximities {ρ a0 : ℝ} {a : Fin 6 → ℝ}
    (hρ : ρ < 1/4) (h0 : 0 < a0)
    (ha : ∀ i, 0 < |a i|) (hcone : ∀ i, |a i| ≤ ρ*a0) :
    ∀ i, Real.log 4 < Real.log (a0/|a i|) := by
  intro i
  have hlt := mul_lt_mul_of_pos_right hρ h0
  have hb : (4:ℝ) < a0/|a i| := by
    apply (lt_div_iff₀ (ha i)).mpr
    have hc := hcone i
    linarith
  exact Real.log_lt_log (by norm_num) hb

theorem uniform_width_radius (C : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/4 ∧ 2*C ≤ Real.log (1/ρ) := by
  let ρ := min (1/8:ℝ) (Real.exp (-2*C))
  have hp : 0 < ρ := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨ρ,hp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  have hl := Real.log_le_log hp (min_le_right (1/8:ℝ) (Real.exp (-2*C)))
  rw [Real.log_exp] at hl
  rw [one_div,Real.log_inv]
  linarith
end ArithCoh.Parshin.ModuliChart
