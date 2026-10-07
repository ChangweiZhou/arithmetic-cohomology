import RequestProject.Parshin.PrymKernelObstructions.ComparisonInterface

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

def averagedRemainder (V torsion tau : Fin 63 → ℝ)
    (κ d t₂ τ₂ cE cF : ℝ) : ℝ :=
  -(4/7)*(∑ i, V i)-5*κ*d-12*d*Real.log 2-12*τ₂+(8/7)*(∑ i, tau i)+
    12*t₂-(8/7)*(∑ i, torsion i)+12*cF-(8/21)*cE

/-- An exact 63-block consumer. The genuine RR identities and measured
source/target cohomological discrepancies remain displayed hypotheses. -/
theorem averaged_RR_consumer (q V torsion tau : Fin 63 → ℝ)
    (q₂ W D κ d t₂ τ₂ cE cF eE eF hav : ℝ)
    (h₂ : 12*q₂=13*W+D+κ*d)
    (hroot : ∀ i, 12*q i=W+D+6*V i+κ*d)
    (hE : eE=(∑ i, (3*(q i+torsion i-tau i)+d/2*Real.log 2))+cE)
    (hF : eF=q₂+t₂-τ₂+cF)
    (haverage : hav=eF-(2/63)*eE) :
    12*hav=7*W-5*D+averagedRemainder V torsion tau κ d t₂ τ₂ cE cF := by
  have hs : 12*(∑ i, q i)=63*(W+D+κ*d)+6*(∑ i, V i) := by
    have h := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
      (fun i _ => hroot i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at h
    norm_num at h
    linarith
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at hE
  norm_num at hE
  unfold averagedRemainder
  linear_combination 12*haverage + 12*hF - (8/21)*hE + h₂ - (2/21)*hs

/-- The one-node correction is an extension change, not an improved test. -/
theorem one_node_budget_equivalence (hinv hdesc D₀ D₁ C : ℝ)
    (h : hinv=hdesc+(16/21)*D₀) :
    hdesc ≤ (4/3)*(D₀+D₁)+C ↔ hinv ≤ (44/21)*D₀+(4/3)*D₁+C := by
  constructor <;> intro hh <;> linarith

theorem one_node_RR_remainder_change (hinv hdesc Rinv Rdesc W D D₀ : ℝ)
    (h : hinv=hdesc+(16/21)*D₀)
    (hdescRR : 12*hdesc=7*W-5*D+Rdesc)
    (hinvRR : 12*hinv=7*W-5*D+Rinv) :
    Rinv=Rdesc+(64/7)*D₀ := by linarith

/-- A metric discrepancy has a separate contribution; it is not silently
absorbed into the finite boundary correction. -/
theorem one_node_with_metric_error (hinv hdesc D₀ finiteError archError : ℝ)
    (h : hinv-hdesc=(48/63)*D₀+finiteError+archError) :
    hinv=hdesc+(16/21)*D₀+finiteError+archError := by linarith

end ArithCoh.Parshin.PrymG3Iteration
