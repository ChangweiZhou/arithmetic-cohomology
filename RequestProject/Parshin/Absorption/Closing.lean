module
public import RequestProject.Parshin.Absorption.Compact
public import RequestProject.Parshin.Absorption.Isogeny
public import RequestProject.Parshin.Absorption.Skeleton
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Absorption

def criterionConstant (B : ℝ) := 6*Real.log 8+3*B+12*Real.log (2*Real.pi)+6*Real.log (2*Real.pi^4)

theorem elliptic_height_sum {h : ℝ} {hE ΔE : Fin 3 → ℝ} {B : ℝ}
    (hiso : |h-(∑ i, hE i)| ≤ Real.log 8/2)
    (hEll : ∀ i, |12*hE i-ΔE i| ≤ B) :
    12*h ≤ (∑ i, ΔE i)+6*Real.log 8+3*B := by
  have hi := (abs_le.mp hiso).2
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (abs_le.mp (hEll i)).2)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  norm_num at hs
  linarith

/-- Noether, the fixed-degree isogeny, compact modular norm and Wilms are
strictly below the final self-intersection inequality. -/
theorem elliptic_quotient_criterion {h e δ0 δ1 δF : ℝ} {hE ΔE : Fin 3 → ℝ} {B : ℝ}
    (hiso : |h-(∑ i, hE i)| ≤ Real.log 8/2)
    (hEll : ∀ i, |12*hE i-ΔE i| ≤ B)
    (hbudget : (∑ i, ΔE i) ≤ 2*δ0)
    (hnoether : 12*h = e+δ0+δ1+δF-12*Real.log (2*Real.pi))
    (hwilms : -6*Real.log (2*Real.pi^4) ≤ δF) :
    e ≤ δ0-δ1+criterionConstant B := by
  have hh := elliptic_height_sum hiso hEll
  unfold criterionConstant
  linarith

theorem full_discriminant_upper {e δ0 δ1 C : ℝ} (hδ1 : 0 ≤ δ1)
    (he : e ≤ δ0-δ1+C) : e ≤ δ0+δ1+C := by linarith

theorem exact_contact {e δ0 δ1 hyp L r : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+4/3*L+r) :
    e-(δ0-δ1) = 4/3*(hyp+L+3*δ1-1/2*δ0)+r := by linarith

theorem contact_bound {e δ0 δ1 hyp L r C CΦ : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+4/3*L+r)
    (hupper : e ≤ δ0-δ1+C) (hr : |r| ≤ CΦ) :
    hyp+L+3*δ1 ≤ 1/2*δ0+3/4*(C+CΦ) := by
  have hi := exact_contact he
  have hl := (abs_le.mp hr).1
  linarith

theorem cost_absorption {E ΔE0 Δ0 ΔE1 ΔE2 c : ℝ}
    (he : 2*E = ΔE0+c*Real.log 2) (hc : c ≤ 16)
    (h1 : 0 ≤ ΔE1) (h2 : 0 ≤ ΔE2)
    (hbudget : ΔE0+ΔE1+ΔE2 ≤ 2*Δ0) : E ≤ Δ0+8*Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

theorem tangential_height_absorption {m n : ℤ} {Δ0 : ℝ} (hn : 0 < n)
    (ha : |(m:ℝ)/(n:ℝ)| ≤ 1)
    (hc : Real.log |(Tangential.G m n:ℝ)| ≤ Δ0+8*Real.log 2) :
    Real.log (n:ℝ) ≤ Δ0/3+(8*Real.log 2-Real.log 3)/3 := by
  have hl := (Tangential.cost_log hn ha).2.1
  linarith
end ArithCoh.Parshin.Absorption
