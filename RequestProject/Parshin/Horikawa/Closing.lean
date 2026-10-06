module
public import RequestProject.Parshin.Horikawa.Normalized
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Horikawa
open ArithCoh.Parshin

def phi (δ modularLog : ℝ) : ℝ := 12*Real.log (2*Real.pi)-δ-2/3*modularLog

theorem intrinsic_identity {h e Δ δ I modularLog : ℝ}
    (hdegree : 18*h = 2*I+2*Δ-modularLog) (hN : noether 3 h e Δ δ) :
    e = 1/3*Δ+4/3*I+phi δ modularLog := by
  unfold noether at hN; unfold phi; norm_num at hN; linarith

theorem stable_splitting {e Δ δ0 δ1 I hyp Φ : ℝ}
    (he : e = 1/3*Δ+4/3*I+Φ) (hΔ : Δ = δ0+δ1) (hI : I = hyp+2*δ1) :
    e = 1/3*δ0+3*δ1+4/3*hyp+Φ := by linarith

theorem coefficient_three_deficit {e Δ δ0 δ1 hyp Φ : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ) (hΔ : Δ = δ0+δ1) :
    e-3*Δ = 4/3*(hyp-2*δ0)+Φ := by linarith

theorem full_degree_cancellation {H J I Δ S r : ℝ}
    (hfull : 27*H-S+r = Δ+9*J+I) :
    36*H-12*J = 4/3*(Δ+I+S-r) := by linarith

theorem same_frame_identity {H J h e Δ δ I S r logG : ℝ}
    (hfull : 27*H-S+r = Δ+9*J+I)
    (hh : h = 3*H-J-1/2*logG) (hN : noether 3 h e Δ δ) :
    e = 1/3*Δ+4/3*I+4/3*S-4/3*r-6*logG-δ+12*Real.log (2*Real.pi) := by
  unfold noether at hN; norm_num at hN; linarith

theorem normalized_modular_norm {H S r logG modularLog : ℝ}
    (hKlein : modularLog = 2*(27*H-S+r)+9*(logG-6*H)) :
    modularLog = -2*S+2*r+9*logG := by linarith

theorem same_frame_phi {S r logG δ modularLog : ℝ}
    (hm : modularLog = -2*S+2*r+9*logG) :
    phi δ modularLog = 4/3*S-4/3*r-6*logG-δ+12*Real.log (2*Real.pi) := by
  unfold phi; linarith

/-- The weaker degree budget retains a positive presentation cost. This
identity prevents using the full-degree cancellation in a degree-21 closing. -/
theorem degree_twentyone_trap {H J I Δ A r : ℝ}
    (hcoarse : 21*H+A+r = Δ+9*J+I) :
    36*H-12*J-Δ = 5/7*Δ+24/7*J+12/7*I-12/7*A-12/7*r := by linarith

theorem gcd_cost_separation (J I : ℝ) :
    12/7*(9*J+I)-12*J = 24/7*J+12/7*I := by ring
end ArithCoh.Parshin.Horikawa
