import Mathlib.Tactic

/-! Necessary and sufficient coefficient thresholds; the field-cost bounds
and global geometric errors remain explicit inputs. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.SzpiroShadow

def effectiveCost (a b ℓ d : ℝ) := a*ℓ-(a-b)*d

lemma effective_cost_bounds (a b ℓ d : ℝ) (hd : 0≤d) (hℓ : d≤ℓ) :
    min a b*ℓ≤effectiveCost a b ℓ d ∧ effectiveCost a b ℓ d≤max a b*ℓ := by
  unfold effectiveCost
  by_cases hab : a≤b
  · rw [min_eq_left hab,max_eq_right hab]
    have h1 := mul_nonneg (sub_nonneg.mpr hab) hd
    have h2 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hℓ)
    constructor <;> nlinarith
  · have hba : b≤a := le_of_not_ge hab
    rw [min_eq_right hba,max_eq_left hba]
    have h1 := mul_nonneg (sub_nonneg.mpr hba) hd
    have h2 := mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hℓ)
    constructor <;> nlinarith

lemma necessary_threshold (T err L ℓ d a b B C : ℝ)
    (hd : 0≤d) (hℓ : d≤ℓ) (hT : T=err+L/2-effectiveCost a b ℓ d)
    (hbound : T≤B) (herr : |err|≤C) :
    L≤2*max a b*ℓ+2*(B+C) := by
  have hc := (effective_cost_bounds a b ℓ d hd hℓ).2
  have he := (abs_le.mp herr).1
  linarith

lemma sufficient_threshold (T err L ℓ d a b exponent K C : ℝ)
    (hd : 0≤d) (hℓ : d≤ℓ) (hT : T=err+L/2-effectiveCost a b ℓ d)
    (hL : L≤exponent*ℓ+K) (hexp : exponent≤2*min a b)
    (herr : |err|≤C) : T≤C+K/2 := by
  have hzero : 0≤ℓ := le_trans hd hℓ
  have hc := (effective_cost_bounds a b ℓ d hd hℓ).1
  have hcoeff := mul_le_mul_of_nonneg_right hexp hzero
  have he := (abs_le.mp herr).2
  linarith
/-- Bounded local different/index ratios bound the normalized average.
A uniform bound on actual local extensions (e.g. a Krasner argument) is
still an external producer; a global degree bound alone is not substituted. -/
lemma normalized_different_bound {ι : Type*} (s : Finset ι)
    (e f a : ι → ℝ) (N C : ℝ) (hN : 0<N)
    (hdeg : ∑ w ∈ s,e w*f w=N)
    (hf : ∀ w ∈ s,0≤f w) (ha : ∀ w ∈ s,a w≤C*e w) :
    (∑ w ∈ s,f w*a w)/N≤C := by
  apply (div_le_iff₀ hN).mpr
  calc
    (∑ w ∈ s,f w*a w)≤∑ w ∈ s,f w*(C*e w) :=
      Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (ha w hw) (hf w hw))
    _ = C*∑ w ∈ s,e w*f w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw;ring
    _ = C*N := by rw [hdeg]
end ArithCoh.Parshin.SzpiroShadow
