module
public import RequestProject.Parshin.Tangential.Arithmetic
public import RequestProject.Parshin.Tangential.Metric
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential

theorem exact_relative {e Δ δ0 δ1 hyp Φ U V N Q rH r0 r1 rΦ : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ) (hΔ : Δ = δ0+δ1)
    (hH : hyp = U+rH) (h0 : δ0 = 8*V+4*N+2*Q+r0) (h1 : δ1 = r1)
    (hΦ : Φ = 4/3*(V-U)+rΦ) :
    e-1/2*Δ+2/3*N = -Q/3-r0/6+5/2*r1+4/3*rH+rΦ := by linarith

theorem exact_contact {δ0 hyp U V N Q rH r0 : ℝ}
    (hH : hyp = U+rH) (h0 : δ0 = 8*V+4*N+2*Q+r0) :
    hyp+(V-U)-1/8*δ0 = -N/2-Q/4+rH-r0/8 := by linarith

theorem relative_budget {e Δ N Q rH r0 r1 rΦ E cH c0 c1 CH C0 C1 CΦ : ℝ}
    (hclose : e-1/2*Δ+2/3*N = -Q/3-r0/6+5/2*r1+4/3*rH+rΦ)
    (hQ : |Q| ≤ Real.log 2) (hH : |rH| ≤ cH*E+CH)
    (h0 : |r0| ≤ c0*E+C0) (h1 : |r1| ≤ c1*E+C1) (hΦ : |rΦ| ≤ CΦ) :
    |e-1/2*Δ+2/3*N| ≤ (c0/6+5/2*c1+4/3*cH)*E+
      (C0/6+5/2*C1+4/3*CH+CΦ+Real.log 2/3) := by
  obtain ⟨hQl,hQu⟩ := abs_le.mp hQ; obtain ⟨hHl,hHu⟩ := abs_le.mp hH
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0; obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨hΦl,hΦu⟩ := abs_le.mp hΦ
  apply abs_le.mpr; constructor <;> nlinarith

theorem coupled_contact_budget {hyp δ0 L N Q rH r0 E cH c0 CH C0 : ℝ}
    (hclose : hyp+L-1/8*δ0 = -N/2-Q/4+rH-r0/8)
    (hQ : |Q| ≤ Real.log 2) (hH : |rH| ≤ cH*E+CH) (h0 : |r0| ≤ c0*E+C0) :
    hyp+L ≤ 1/8*δ0+(cH+c0/8)*E+CH+C0/8+Real.log 2/4-N/2 := by
  have hQl := (abs_le.mp hQ).1; have hHu := (abs_le.mp hH).2; have h0l := (abs_le.mp h0).1
  nlinarith

theorem height_cost_upper {e Δ N E K C : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hE : E ≤ 3*N+Real.log 4) (hbound : |e-1/2*Δ+2/3*N| ≤ K*E+C) :
    e ≤ 1/2*Δ+3*K*N+(C+K*Real.log 4) := by
  have hh := (abs_le.mp hbound).2; have hm := mul_le_mul_of_nonneg_left hE hK
  nlinarith

theorem finite_contact_height {hyp δ0 L N E K C : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hK : 0 ≤ K) (hE : E ≤ 3*N+Real.log 4)
    (hcontact : hyp+L ≤ 1/8*δ0+K*E+C-N/2) :
    hyp ≤ 1/8*δ0+3*K*N+(C+K*Real.log 4) := by
  have hm := mul_le_mul_of_nonneg_left hE hK; nlinarith
end ArithCoh.Parshin.Tangential
