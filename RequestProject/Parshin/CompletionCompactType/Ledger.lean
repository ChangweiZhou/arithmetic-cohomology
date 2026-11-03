module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CompletionCompactType
noncomputable section

def L3 : ℝ := 13/8 - 82*Real.log 2 - 18*Real.log Real.pi
def A (C0 : ℝ) : ℝ := C0 - (5/2)*Real.log 2
def CW (C0 c3 : ℝ) : ℝ := 12*A C0 - L3 + c3

theorem genus_three_wall :
    (2*(3:ℝ)-(2*3+50)*Real.log 2+(6-8*3)*Real.log Real.pi-
      26*Real.log (3-1)-35/8) = L3 := by
  norm_num [L3]; ring

theorem completion_constant (C0 c3 : ℝ) :
    CW C0 c3 = 12*C0+52*Real.log 2+18*Real.log Real.pi-13/8+c3 := by
  unfold CW A L3; ring

theorem integral_kappa_accounting (θ : ℝ) :
    -1-(5/4)*2+θ-2 = -11/2+θ := by ring

theorem denominator_kappa_accounting (θ k : ℝ) :
    -1+2*(-3/2+k/2)+θ-2-k = -6+θ := by ring

/-- The index bound is an input from the integral comparison, not a geometric axiom. -/
theorem dyadic_interval (θ κ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 3)
    (hκ : κ = (-11/2+θ)*Real.log 2 ∨ κ = (-6+θ)*Real.log 2) :
    -6*Real.log 2 ≤ κ ∧ κ ≤ -(5/2)*Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases hκ with hκ | hκ <;> rw [hκ] <;> constructor <;> nlinarith [hθ.1, hθ.2]

/-- All quantities use one common degree normalization and the specified frame. -/
theorem height_ceiling (h Dodd κ C0 : ℝ)
    (hh : h ≤ Dodd/4+κ+C0) (hκ : κ ≤ -(5/2)*Real.log 2) :
    h ≤ Dodd/4+A C0 := by unfold A; linarith

theorem height_margin (h Dodd D2 δ C0 : ℝ)
    (hh : h ≤ Dodd/4+A C0) (hδ : L3 ≤ δ) :
    3*h-((Dodd+D2)+δ) ≤ -Dodd/4-D2+3*A C0-L3 := by linarith

/-- Completion is conditional on the genuine normalized Noether identity. -/
theorem self_intersection_ceiling (h W Dodd D2 δ C0 c3 : ℝ)
    (hh : h ≤ Dodd/4+A C0) (hδ : L3 ≤ δ)
    (hN : 12*h = W+(Dodd+D2)+δ-c3) :
    W+D2 ≤ 2*Dodd+CW C0 c3 := by unfold CW; linarith

theorem total_discriminant_ceiling (W Dodd D2 C0 c3 : ℝ)
    (hW : W+D2 ≤ 2*Dodd+CW C0 c3) (h2 : 0 ≤ D2) :
    W ≤ 2*(Dodd+D2)+CW C0 c3 := by linarith

theorem self_intersection_margin (W Dodd D2 δ C0 c3 : ℝ)
    (hW : W+D2 ≤ 2*Dodd+CW C0 c3) (hδ : L3 ≤ δ) :
    W-3*((Dodd+D2)+δ) ≤ -Dodd-4*D2+CW C0 c3-3*L3 := by linarith

/-- Separating and nonseparating totals are identified explicitly. -/
theorem compact_type_ceiling (W Dodd D2 D0 D1 C0 c3 : ℝ)
    (hW : W+D2 ≤ 2*Dodd+CW C0 c3) (h0 : D0 = Dodd) (h1 : D1 = D2) :
    W+D1 ≤ 2*D0+CW C0 c3 := by simpa [h0,h1] using hW
end
end ArithCoh.Parshin.CompletionCompactType
