import RequestProject.Parshin.PrymKernelComparison.ExactSequence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymKernelComparison

/-- Degree of a specified section from its finite orders and archimedean
negative log norms. This is a numerical ledger, not a constructed line bundle. -/
def sectionDegree {V S : Type*} [Fintype V] [Fintype S]
    (order logNv : V → ℝ) (negativeLogNorm : S → ℝ) : ℝ :=
  ∑ v, order v * logNv v + ∑ σ, negativeLogNorm σ

theorem sectionDegree_add {V S : Type*} [Fintype V] [Fintype S]
    (a b logNv : V → ℝ) (x y : S → ℝ) :
    sectionDegree (a+b) logNv (x+y) =
      sectionDegree a logNv x + sectionDegree b logNv y := by
  simp only [sectionDegree,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem sectionDegree_nonneg {V S : Type*} [Fintype V] [Fintype S]
    (a logNv : V → ℝ) (x : S → ℝ) (ha : ∀ v, 0 ≤ a v)
    (hv : ∀ v, 0 ≤ logNv v) (hx : ∀ σ, 0 ≤ x σ) :
    0 ≤ sectionDegree a logNv x := by
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (ha v) (hv v))
    (Finset.sum_nonneg fun σ _ => hx σ)

/-- GRR's degree-two coefficient, as polynomial arithmetic only. -/
def rrCoefficient (n : ℝ) : ℝ := n^2/2-n/2+1/12

theorem rrCoefficient_one : rrCoefficient 1 = 1/12 := by norm_num [rrCoefficient]
theorem rrCoefficient_two : rrCoefficient 2 = 13/12 := by norm_num [rrCoefficient]

/-- The class ledger is conditional on the displayed geometric identifications.
In particular this theorem does not prove GRR or construct a universal Prym bundle. -/
theorem genus_three_class_ledger (lmb E P W F K : ℝ)
    (hE : E = 63*(3*lmb)) (hP : P = 2*(3*lmb)) (hW : W = E-P)
    (hF : F = 13*lmb) (hK : K = E-F) :
    E = 189*lmb ∧ P = 6*lmb ∧ W = 183*lmb ∧ K = 176*lmb ∧
      F-P = 7*lmb ∧ W-K = 7*lmb ∧ F-E+K = 0 := by
  subst E; subst P; subst W; subst F; subst K
  and_intros <;> ring

/-- Expansion of three explicitly supplied arithmetic RR equalities. -/
theorem pair_RR_expansion (q₂ qη qξ W D Vη Vξ κ d : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d)
    (hη : 12*qη = W+D+6*Vη+κ*d)
    (hξ : 12*qξ = W+D+6*Vξ+κ*d) :
    12*(q₂-3*qη-3*qξ) = 7*W-5*D-18*(Vη+Vξ)-5*κ*d := by
  linear_combination h₂ - 3*hη - 3*hξ

/-- Both metric corrections and both vertical twist terms are retained. -/
def metricRemainder (Vη Vξ κ d τ₂ τη τξ : ℝ) : ℝ :=
  -18*(Vη+Vξ)-5*κ*d-12*d*Real.log 2+12*(-τ₂+3*τη+3*τξ)

theorem pair_metric_converter (q₂ qη qξ W D Vη Vξ κ d τ₂ τη τξ L : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d)
    (hη : 12*qη = W+D+6*Vη+κ*d)
    (hξ : 12*qξ = W+D+6*Vξ+κ*d)
    (hL : L = q₂-3*qη-3*qξ-d*Real.log 2-τ₂+3*τη+3*τξ) :
    12*L = 7*W-5*D+metricRemainder Vη Vξ κ d τ₂ τη τξ := by
  dsimp [metricRemainder]
  linear_combination 12*hL + pair_RR_expansion q₂ qη qξ W D Vη Vξ κ d h₂ hη hξ

theorem kernel_degree_converter (W D R L M G : ℝ)
    (hRR : 12*L = 7*W-5*D+R) (hfactor : L = M+G) :
    7*W-5*D = 12*(M+G)-R := by
  linear_combination -hRR + 12*hfactor

theorem degree_test_iff (W D R H M G : ℝ)
    (h : 7*W-5*D = 12*(M+G)-R) :
    W ≤ 3*D+H ↔ M+G ≤ (4/3)*D+(7*H+R)/12 := by
  constructor <;> intro hh <;> linarith

/-- Nonnegativity of the gain gives no upper bound on the total degree,
even when the packet comparison degree is zero. -/
theorem nonnegative_gain_insufficient (bound : ℝ) :
    ∃ M G : ℝ, M = 0 ∧ 0 ≤ G ∧ bound < M+G := by
  refine ⟨0,max 0 bound + 1,rfl,?_,?_⟩ <;> have h := le_max_right (0:ℝ) bound
  · have := le_max_left (0:ℝ) bound; linarith
  · linarith

/-- Exact local plumbing coordinate calculation; no analytic degeneration
estimate is inferred from this polynomial identity. -/
theorem branch_node_coordinate {k : Type*} [Field k] [CharZero k]
    (x y t : k) (hy : y^2 = x*(x-t)) :
    (y-(x-t/2))*(y+(x-t/2)) = -(t^2)/4 := by
  linear_combination hy

/-- The quoted asymptotic coefficients cancel at δ/6, not δ/12.
These are coefficient calculations, not a proof of the δ asymptotic. -/
theorem genus_three_asymptotic_coefficients :
    (1:ℚ) + (-6)/6 = 0 ∧ (22/9:ℚ)/6 = 11/27 ∧
      (1:ℚ) + (-6)/12 = 1/2 := by norm_num

end ArithCoh.Parshin.PrymKernelComparison
