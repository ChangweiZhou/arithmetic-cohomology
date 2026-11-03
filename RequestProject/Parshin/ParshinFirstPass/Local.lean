import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Exact finite decomposition accounting. The degree identity and the
lower bound on different exponents must be supplied by arithmetic geometry. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ParshinFirstPass
variable {ι : Type*}

def reducedCoeff (m N : ℕ) (s : Finset ι) (f : ι → ℕ) : ℝ :=
  m*(∑ w ∈ s,(f w : ℝ))/N

def differentCoeff (N : ℕ) (s : Finset ι) (f a : ι → ℕ) : ℝ :=
  (∑ w ∈ s,(f w : ℝ)*a w)/N

def wildCoeff (N : ℕ) (s : Finset ι) (e f a : ι → ℕ) : ℝ :=
  (∑ w ∈ s,(f w : ℝ)*((a w : ℝ)-e w+1))/N

theorem complement (m N : ℕ) (s : Finset ι) (e f a : ι → ℕ)
    (hN : N≠0) (hdegree : ∑ w ∈ s,e w*f w=N) :
    reducedCoeff m N s f+m*differentCoeff N s f a=
      m+m*wildCoeff N s e f a := by
  have hdeg : ∑ w ∈ s,(f w : ℝ)*e w=(N : ℝ) := by
    simpa [Nat.cast_sum,Nat.cast_mul,mul_comm] using congrArg (Nat.cast : ℕ → ℝ) hdegree
  have hb : (∑ w ∈ s,(f w : ℝ))+(∑ w ∈ s,(f w : ℝ)*a w)=
      (∑ w ∈ s,(f w : ℝ)*e w)+(∑ w ∈ s,(f w : ℝ)*((a w : ℝ)-e w+1)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw;ring
  unfold reducedCoeff differentCoeff wildCoeff
  rw [hdeg] at hb
  have hn : (N : ℝ)≠0 := by exact_mod_cast hN
  field_simp
  nlinarith [congrArg (fun x : ℝ => (m : ℝ)*x) hb]

theorem wild_nonnegative (N : ℕ) (s : Finset ι) (e f a : ι → ℕ)
    (he : ∀ w ∈ s,0<e w) (ha : ∀ w ∈ s,e w-1≤a w) :
    0≤wildCoeff N s e f a := by
  apply div_nonneg _ (Nat.cast_nonneg N)
  apply Finset.sum_nonneg
  intro w hw
  apply mul_nonneg (Nat.cast_nonneg _)
  have hnat : e w≤a w+1 := by have := he w hw;have := ha w hw;omega
  have hr : (e w : ℝ)≤a w+1 := by exact_mod_cast hnat
  linarith

theorem tame_wild_zero (N : ℕ) (s : Finset ι) (e f a : ι → ℕ)
    (he : ∀ w ∈ s,0<e w) (ha : ∀ w ∈ s,a w=e w-1) :
    wildCoeff N s e f a=0 := by
  unfold wildCoeff
  have hz : ∑ w ∈ s,(f w : ℝ)*((a w : ℝ)-e w+1)=0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have hnat : a w+1=e w := by have := he w hw;have := ha w hw;omega
    have hr : (a w : ℝ)+1=e w := by exact_mod_cast hnat
    have : (a w : ℝ)-e w+1=0 := by linarith
    rw [this,mul_zero]
  rw [hz,zero_div]

theorem local_log_complement (m N : ℕ) (s : Finset ι) (e f a : ι → ℕ)
    (hN : N≠0) (hdegree : ∑ w ∈ s,e w*f w=N) (p : ℝ) :
    reducedCoeff m N s f*Real.log p+m*(differentCoeff N s f a*Real.log p)=
      m*Real.log p+m*(wildCoeff N s e f a*Real.log p) := by
  nlinarith [congrArg (fun x : ℝ => x*Real.log p) (complement m N s e f a hN hdegree)]
end ArithCoh.Parshin.ParshinFirstPass
