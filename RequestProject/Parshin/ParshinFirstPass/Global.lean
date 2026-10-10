import RequestProject.Parshin.ParshinFirstPass.Local

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ParshinFirstPass

def parshinDefect (W Rred delta d c₁ c₂ : ℝ) : ℝ :=
  W-c₁*(Rred+delta)-4*c₂*d

/-- Sum the local one-node complement. The logarithmic radical is represented
by the sum of prime logarithms; identification with an actual radical remains
an arithmetic input. -/
theorem global_complement {ι : Type*} (s : Finset ι) (Rred d wild logp : ι → ℝ)
    (h : ∀ p ∈ s,Rred p+d p=logp p+wild p) :
    (∑ p ∈ s,Rred p)=(∑ p ∈ s,logp p)-(∑ p ∈ s,d p)+(∑ p ∈ s,wild p) := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp;linarith [h p hp]

theorem thickness_gap (D Rred logDelta logRad dbad wild : ℝ)
    (hD : D=logDelta/6) (hR : Rred=logRad-dbad+wild) :
    D-Rred=logDelta/6-logRad+dbad-wild := by rw [hD,hR];ring

/-- Exact equation (4.1); the same-metric thick identity is visible. -/
theorem defect_reduction (W D Rred delta A logDelta logRad dbad dother wild c₁ c₂ : ℝ)
    (hW : W=3*D+3*delta+A) (hD : D=logDelta/6)
    (hR : Rred=logRad-dbad+wild) :
    parshinDefect W Rred delta (dbad+dother) c₁ c₂=
      A+(3-c₁)*delta+logDelta/2-c₁*logRad+(c₁-4*c₂)*dbad-c₁*wild-4*c₂*dother := by
  unfold parshinDefect;rw [hW,hD,hR];ring

theorem balanced_reduction (W D Rred delta A logDelta logRad dbad dother wild : ℝ)
    (hW : W=3*D+3*delta+A) (hD : D=logDelta/6)
    (hR : Rred=logRad-dbad+wild) :
    parshinDefect W Rred delta (dbad+dother) 3 (3/4)=
      A+logDelta/2-3*logRad-3*wild-3*dother := by
  rw [defect_reduction W D Rred delta A logDelta logRad dbad dother wild 3 (3/4) hW hD hR]
  ring

/-- Bounded geometric defect and economical-field cost give both directions
of comparison with the logarithmic radical obstruction. Tameness is explicit. -/
theorem balanced_error_bound (P A logDelta logRad dother C B : ℝ)
    (hP : P=A+logDelta/2-3*logRad-3*dother)
    (hA : |A|≤C) (hd : |dother|≤B) :
    |P-(logDelta/2-3*logRad)|≤C+3*B := by
  have he : P-(logDelta/2-3*logRad)=A-3*dother := by rw [hP];ring
  rw [he]
  calc
    |A-3*dother|≤|A|+|3*dother| := by simpa [sub_eq_add_neg] using abs_add_le A (-(3*dother))
    _≤C+3*B := by rw [abs_mul];norm_num;linarith

/-- The logarithmic obstruction is equivalent to the single-polynomial
radical estimate, with an explicit multiplicative constant. -/
theorem radical_estimate_iff (Δ rad C : ℝ) (hΔ : 0<Δ) (hrad : 0<rad) :
    Real.log Δ/2-3*Real.log rad≤C ↔ Δ≤Real.exp (2*C)*rad^6 := by
  have hp : 0<Real.exp (2*C)*rad^6 := mul_pos (Real.exp_pos _) (pow_pos hrad _)
  rw [← Real.log_le_log_iff hΔ hp,Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hrad.ne'),
    Real.log_exp,Real.log_pow]
  norm_num
  constructor <;> intro h <;> linarith
end ArithCoh.Parshin.ParshinFirstPass
