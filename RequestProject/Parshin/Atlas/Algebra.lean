module
public import RequestProject.Parshin.AllPrime
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil ArithCoh.Parshin.AllPrime

def finiteSlope (μ : ℝ) := (9-2/9*μ)/(27-μ)

theorem finite_closing_identity (V L : ℝ) :
    (9*V-2/9*L)-13/18*(27*V-L) = 1/2*(L-21*V) := by ring

theorem infinity_closing_identity (V L : ℝ) :
    (9*V+43/6*L)-43/126*(27*V+21*L) = -3/14*V := by ring

theorem proximity_closing_identity {μ : ℝ} (hμ : μ < 27) (V L : ℝ) :
    (9*V-2/9*L)-finiteSlope μ*(27*V-L) = 3/(27-μ)*(L-μ*V) := by
  have hn : 27-μ ≠ 0 := by linarith
  unfold finiteSlope
  field_simp [hn]
  <;> ring

theorem slopes : finiteSlope 21 = 13/18 ∧ finiteSlope 2 = 77/225 ∧
    (1/3:ℝ) < 43/126 ∧ (43/126:ℝ) < 77/225 ∧
    (77/225:ℝ)-43/126 = 1/1050 := by norm_num [finiteSlope]

theorem roth_slope_difference {η : ℝ} (hη : η < 25) :
    finiteSlope (2+η)-77/225 = 3*η/(25*(25-η)) := by
  have hn : 25-η ≠ 0 := by linarith
  have hn2 : 27-(2+η) ≠ 0 := by linarith
  unfold finiteSlope
  field_simp [hn,hn2]
  <;> ring

theorem choose_roth_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ finiteSlope (2+η) < 77/225+ε := by
  let η := min (1/2:ℝ) (100*ε)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηε : η ≤ 100*ε := min_le_right _ _
  refine ⟨η,hη,hη1,?_⟩
  have hd := roth_slope_difference (by linarith : η < 25)
  have hp : 0 < 25*(25-η) := mul_pos (by norm_num) (by linarith)
  have hh : 3*η/(25*(25-η)) < ε := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith
  linarith

theorem global_defect_formula {h e Δ δ H J G A I rD rQ : ℝ}
    (hN : noether 3 h e Δ δ)
    (hh : h = 3*H-J-1/2*Real.log G)
    (hD : Δ = 27*H-A-6*I+rD)
    (hQ : δ+6*Real.log G = 11/9*A+47/6*I+rQ) :
    e+12*J = 9*H-2/9*A-11/6*I+(-rD-rQ+12*Real.log (2*Real.pi)) := by
  unfold noether at hN
  linarith

theorem metric_cancellation (L b c r : ℝ) :
    6*(b*Real.log L)+ (c*L-6*b*Real.log L+r) = c*L+r := by ring

/-- Boundary normalization is unchanged by changing to the reciprocal frame. -/
theorem reference_frame_transition {t : ℝ} (ht : t ≠ 0) :
    (1+t⁻¹^2)^3*t^6 = (1+t^2)^3 := by field_simp <;> ring
end ArithCoh.Parshin.Atlas
