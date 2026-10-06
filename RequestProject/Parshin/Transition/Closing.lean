module
public import RequestProject.Parshin.Transition.Finite
public import RequestProject.Parshin.Transition.Metric
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Transition

/-- Cancellation before replacing the Euclidean norm by B. -/
theorem closing_before_norm {e δ0 δ1 hyp Φ M N Q U r0 r1 rH R : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ)
    (h0 : δ0 = 2*(M+N)+r0) (h1 : δ1 = r1) (hH : hyp = U+rH)
    (hΦ : Φ = 8/9*Q-4/3*U-2/9*M+2/9*Real.log 3+R) :
    e = 4/9*M+2/3*N+8/9*Q+
      (r0/3+3*r1+4/3*rH+2/9*Real.log 3+R) := by linarith

theorem closing_error {r0 r1 rH R q C0 C1 CH CR : ℝ}
    (h0 : |r0| ≤ C0) (h1 : |r1| ≤ C1) (hH : |rH| ≤ CH) (hR : |R| ≤ CR)
    (hq0 : 0 ≤ q) (hq2 : q ≤ Real.log 2) :
    |r0/3+3*r1+4/3*rH+2/9*Real.log 3+R-8/9*q| ≤
      C0/3+3*C1+4/3*CH+CR+2/9*Real.log 3+8/9*Real.log 2 := by
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  obtain ⟨hl0,hu0⟩ := abs_le.mp h0; obtain ⟨hl1,hu1⟩ := abs_le.mp h1
  obtain ⟨hlH,huH⟩ := abs_le.mp hH; obtain ⟨hlR,huR⟩ := abs_le.mp hR
  apply abs_le.mpr; constructor <;> linarith

theorem exact_residual {e Δ M N re r0 r1 : ℝ}
    (he : e = 4/9*M+14/9*N+re) (hd : Δ = 2*(M+N)+r0+r1) :
    e-7/9*Δ = -10/9*M+re-7/9*(r0+r1) := by linarith

theorem endpoint_bound {e Δ M N re r0 r1 Ce C0 C1 : ℝ}
    (he : e = 4/9*M+14/9*N+re) (hd : Δ = 2*(M+N)+r0+r1)
    (hM : 0 ≤ M) (heR : |re| ≤ Ce) (h0 : |r0| ≤ C0) (h1 : |r1| ≤ C1) :
    e ≤ 7/9*Δ+Ce+7/9*(C0+C1) := by
  have hr := exact_residual he hd
  have hh := (abs_le.mp heR).2; have hl0 := (abs_le.mp h0).1; have hl1 := (abs_le.mp h1).1
  linarith

/-- Full fixed-family theorem from finite divisor comparisons and the
corrected metric formula, with a concrete uniform error constant. -/
theorem global_formula {u v : ℤ} {a e δ0 δ1 hyp Φ r0 r1 rH R C0 C1 CH CR : ℝ}
    (hu : u ≠ 0) (hv : 0 < v) (ha : a^2 = 1/2)
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ)
    (h0 : δ0 = 2*Real.log |(P u v:ℝ)|+r0) (h1 : δ1 = r1)
    (hH : hyp = Real.log |(u:ℝ)|+rH)
    (hΦ : Φ = 4/3*ell u v 0+2/9*(ell u v a+ell u v (-a))+R)
    (hr0 : |r0| ≤ C0) (hr1 : |r1| ≤ C1) (hrH : |rH| ≤ CH) (hrR : |R| ≤ CR) :
    |e-(4/9*Real.log |(A u v:ℝ)|+14/9*Real.log (B u v:ℝ))| ≤
      C0/3+3*C1+4/3*CH+CR+2/9*Real.log 3+8/9*Real.log 2 := by
  rw [log_factorization hu hv] at h0
  have hm := metric_rational hu ha hΦ
  have hc := closing_before_norm he h0 h1 hH hm
  have hb := logarithmic_bounds hu hv
  have herr := closing_error hr0 hr1 hrH hrR hb.2.2.1 hb.2.2.2
  have hid : e-(4/9*Real.log |(A u v:ℝ)|+14/9*Real.log (B u v:ℝ)) =
      r0/3+3*r1+4/3*rH+2/9*Real.log 3+R-8/9*(Real.log (B u v:ℝ)-Real.log ((u:ℝ)^2+(v:ℝ)^2)) := by linarith
  rw [hid]; exact herr

theorem compact_subchart {hyp δ0 Δ e L rH r0 rΔ re CH C0 CΔ Ce : ℝ}
    (hH : hyp = L+rH) (h0 : δ0 = 8*L+r0)
    (hd : Δ = 8*L+rΔ) (he : e = 4*L+re)
    (hrH : |rH| ≤ CH) (hr0 : |r0| ≤ C0) (hrΔ : |rΔ| ≤ CΔ) (hre : |re| ≤ Ce) :
    |hyp-1/8*δ0| ≤ CH+C0/8 ∧ |e-1/2*Δ| ≤ Ce+CΔ/2 := by
  obtain ⟨hlH,huH⟩ := abs_le.mp hrH; obtain ⟨hl0,hu0⟩ := abs_le.mp hr0
  obtain ⟨hld,hud⟩ := abs_le.mp hrΔ; obtain ⟨hle,hue⟩ := abs_le.mp hre
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
end ArithCoh.Parshin.Transition
