import RequestProject.Parshin.ParshinFirstPass.Global

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.SzpiroShadow

def szpiroDefect (delta conductor : ℝ) : ℝ := Real.log delta/2-3*Real.log conductor

/-- Minimal discriminant and conductor identities are explicit inputs; this
proves the exact comparison after those geometric/arithmetic producers. -/
theorem companion_szpiro_defect (Δ rad : ℝ) (f : ℕ) (hΔ : 0<Δ) (hr : 0<rad) :
    szpiroDefect (16*Δ) ((2:ℝ)^f*rad)=
      Real.log Δ/2-3*Real.log rad+(2-3*(f:ℝ))*Real.log 2 := by
  have h16 : Real.log (16:ℝ)=4*Real.log 2 := by
    have := Real.log_pow (2:ℝ) 4
    norm_num at this
    exact this
  unfold szpiroDefect
  rw [Real.log_mul (by norm_num) hΔ.ne',Real.log_mul (by positivity) hr.ne',
    Real.log_pow,h16]
  ring

theorem exact_szpiro_comparison (P A Δ rad small : ℝ) (f : ℕ)
    (hΔ : 0<Δ) (hr : 0<rad)
    (hP : P=A+Real.log Δ/2-3*Real.log rad-3*small) :
    P=szpiroDefect (16*Δ) ((2:ℝ)^f*rad)+A+(3*(f:ℝ)-2)*Real.log 2-3*small := by
  rw [companion_szpiro_defect Δ rad f hΔ hr,hP];ring

/-- Uniform comparison bound, using the actual f2 range in the source.
The f2 range is supplied, not a proved Tate algorithm result. -/
theorem comparison_error_bound (P A S small C B : ℝ) (f : ℕ)
    (hf : 2≤f ∧ f≤4) (hP : P=S+A+(3*(f:ℝ)-2)*Real.log 2-3*small)
    (hA : |A|≤C) (hb : |small|≤B) :
    |P-S|≤C+10*Real.log 2+3*B := by
  have hflo : (2:ℝ)≤f := by exact_mod_cast hf.1
  have hfhi : (f:ℝ)≤4 := by exact_mod_cast hf.2
  have hl : 0≤Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hterm : |(3*(f:ℝ)-2)*Real.log 2|≤10*Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hl)]
    nlinarith
  have htri := abs_add_le A ((3*(f:ℝ)-2)*Real.log 2)
  have htri2 := abs_add_le (A+(3*(f:ℝ)-2)*Real.log 2) (-(3*small))
  have hsmall : |-(3*small)|≤3*B := by rw [abs_neg,abs_mul];norm_num;linarith
  rw [hP]
  have he : S+A+(3*(f:ℝ)-2)*Real.log 2-3*small-S=
      (A+(3*(f:ℝ)-2)*Real.log 2)+-(3*small) := by ring
  rw [he];linarith

/-- Bounded error yields equivalence of uniform upper bounds, in both
 directions. Applied to the previous theorem this is the conditional C4. -/
theorem uniform_upper_bound_iff {ι : Type*} (P S : ι → ℝ) (C : ℝ)
    (h : ∀ i,|P i-S i|≤C) :
    (∃ B : ℝ,∀ i,P i≤B) ↔ (∃ B : ℝ,∀ i,S i≤B) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B+C,fun i=>?_⟩
    have := (abs_le.mp (h i)).1
    linarith [hB i]
  · rintro ⟨B,hB⟩
    refine ⟨B+C,fun i=>?_⟩
    have := (abs_le.mp (h i)).2
    linarith [hB i]
end ArithCoh.Parshin.SzpiroShadow
