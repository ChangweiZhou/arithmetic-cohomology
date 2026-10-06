module
public import RequestProject.Parshin.Transition.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Transition

theorem subchart_log_identities {u v : ℝ} (hv : 0 < v) (hu : u ≠ 0)
    (hA : v^2-2*u^2 ≠ 0) :
    Real.log |u| = Real.log v+Real.log |u/v| ∧
    Real.log |v^2-2*u^2| = 2*Real.log v+Real.log |1-2*(u/v)^2| ∧
    Real.log (v^2+2*u^2) = 2*Real.log v+Real.log (1+2*(u/v)^2) := by
  have huf : u = v*(u/v) := by field_simp
  have haf : v^2-2*u^2 = v^2*(1-2*(u/v)^2) := by field_simp
  have hbf : v^2+2*u^2 = v^2*(1+2*(u/v)^2) := by field_simp
  have hfA : 1-2*(u/v)^2 ≠ 0 := by intro h; rw [haf,h,mul_zero] at hA; contradiction
  constructor
  · calc
      Real.log |u| = Real.log |v*(u/v)| := congrArg (fun x : ℝ => Real.log |x|) huf
      _ = Real.log v+Real.log |u/v| := by rw [abs_mul,abs_of_pos hv,Real.log_mul hv.ne' (abs_ne_zero.mpr (div_ne_zero hu hv.ne'))]
  constructor
  · rw [haf,abs_mul,abs_of_pos (pow_pos hv 2),Real.log_mul (pow_pos hv 2).ne' (abs_ne_zero.mpr hfA),Real.log_pow]
    norm_num
  · rw [hbf,Real.log_mul (pow_pos hv 2).ne' (by positivity),Real.log_pow]
    norm_num

theorem compact_shape_bounds {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {s : X → ℝ} (hs : Continuous s) (hs0 : ∀ x, s x ≠ 0)
    (hnode : ∀ x, 1-2*(s x)^2 ≠ 0) :
    ∃ CU CM CN : ℝ, ∀ x,
      |Real.log (|s x|)| ≤ CU ∧ |Real.log (|1-2*(s x)^2|)| ≤ CM ∧
      |Real.log (1+2*(s x)^2)| ≤ CN := by
  have hU : Continuous (fun x => Real.log |s x|) := hs.abs.log (fun x => abs_ne_zero.mpr (hs0 x))
  have hM : Continuous (fun x => Real.log |1-2*(s x)^2|) :=
    (continuous_const.sub (continuous_const.mul (hs.pow 2))).abs.log (fun x => abs_ne_zero.mpr (hnode x))
  have hN : Continuous (fun x => Real.log (1+2*(s x)^2)) :=
    (continuous_const.add (continuous_const.mul (hs.pow 2))).log (fun x => by
      have hp : (0:ℝ) < 1+2*(s x)^2 := by nlinarith [sq_nonneg (s x)]
      exact hp.ne')
  obtain ⟨CU,hCU⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound hU
  obtain ⟨CM,hCM⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound hM
  obtain ⟨CN,hCN⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound hN
  exact ⟨CU,CM,CN,fun x => ⟨hCU x,hCM x,hCN x⟩⟩

/-- Derive the compact corollary from bounded shape logs, rather than
assuming the coefficient 1/8 or 1/2. -/
theorem compact_subchart_from_shapes {hyp δ0 Δ e U M N L CH C0 C1 Ce CU CM CN : ℝ}
    (hH : |hyp-U| ≤ CH) (h0 : |δ0-2*(M+N)| ≤ C0) (h1 : |Δ-δ0| ≤ C1)
    (he : |e-(4/9*M+14/9*N)| ≤ Ce)
    (hU : |U-L| ≤ CU) (hM : |M-2*L| ≤ CM) (hN : |N-2*L| ≤ CN) :
    |hyp-1/8*δ0| ≤ CH+CU+(C0+2*CM+2*CN)/8 ∧
    |e-1/2*Δ| ≤ Ce+4/9*CM+14/9*CN+(C0+C1+2*CM+2*CN)/2 := by
  obtain ⟨hHl,hHu⟩ := abs_le.mp hH; obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1; obtain ⟨hel,heu⟩ := abs_le.mp he
  obtain ⟨hUl,hUu⟩ := abs_le.mp hU; obtain ⟨hMl,hMu⟩ := abs_le.mp hM; obtain ⟨hNl,hNu⟩ := abs_le.mp hN
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
end ArithCoh.Parshin.Transition
