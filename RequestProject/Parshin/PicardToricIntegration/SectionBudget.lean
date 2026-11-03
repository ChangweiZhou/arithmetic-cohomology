import RequestProject.Parshin.PicardXLC.IndexValuation
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The ninth-power rational section and arithmetic consumer, with geometric
height/Noether identities left explicit. No modular divisor formula is used. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration

/-- This order is produced from an actual unit factorization, not stipulated as 3n. -/
theorem ninth_section_order {p : ℕ} [Fact p.Prime] (delta s a : ℚ)
    (hs : s≠0) (ha : a≠0) (hu : padicValRat p a=0) (he : delta=s^6*a) :
    padicValRat p (delta^2/s^9)=3*padicValRat p s :=
  PicardXLC.scalar_chi9_order_of_unit delta s a hs ha hu he

/-- Degree normalization of all places above one rational prime, retaining thickness. -/
theorem normalized_ninth_degree {ι : Type*} (S : Finset ι)
    (n e : ι→ℝ) (f : ι→ℝ) (k d L : ℝ) (hd : d≠0)
    (hn : ∀ w ∈ S, 6*n w=e w*k) (hdegree : ∑ w ∈ S, e w*f w=d) :
    (∑ w ∈ S, 3*n w*f w)*L/d=k*L/2 ∧
    (∑ w ∈ S, n w*f w)*L/d=k*L/6 := by
  have heq : 6*(∑ w ∈ S, n w*f w)=d*k := by
    rw [Finset.mul_sum]
    calc
      (∑ w ∈ S, 6*(n w*f w))=∑ w ∈ S, (e w*f w)*k := by
        apply Finset.sum_congr rfl
        intro w hw
        linear_combination f w*(hn w hw)
      _=d*k := by rw [←Finset.sum_mul,hdegree]
  have ho : (∑ w ∈ S, 3*n w*f w)=3*(∑ w ∈ S, n w*f w) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    ring
  constructor
  · rw [ho];field_simp;linear_combination L*heq
  · field_simp;linear_combination L*heq

/-- The two displayed same-model identities give the full thickness-weighted defect. -/
theorem ninth_noether_identity (h W D delta logNorm c9 cN : ℝ)
    (hS : 9*h=3*D-logNorm+c9) (hN : 12*h=W+D+delta+cN) :
    W-3*(D+delta)=-(4/3)*logNorm-4*delta+(4/3)*c9-cN := by linarith

def toricProfile (N delta : ℝ→ℝ) (c9 cN x : ℝ) : ℝ :=
  -(4/3)*Real.log (N x)-4*delta x+(4/3)*c9-cN

lemma toric_profile_continuous (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1)) (c9 cN : ℝ) :
    ContinuousOn (toricProfile N delta c9 cN) (Set.Icc (0:ℝ) 1) := by
  have hl := hN.log (fun x hx => (hpos x hx).ne')
  unfold toricProfile
  fun_prop

/-- Compactness derives the bound; it is not assumed as a desired inequality. -/
theorem toric_uniform_arithmetic_bound {ι : Type*} (N delta : ℝ→ℝ)
    (hN : ContinuousOn N (Set.Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0<N x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1)) (c9 cN : ℝ)
    (e h W D : ι→ℝ) (hm : ∀ i, e i ∈ Set.Icc (0:ℝ) 1)
    (hS : ∀ i, 9*h i=3*D i-Real.log (N (e i))+c9)
    (hNoether : ∀ i, 12*h i=W i+D i+delta (e i)+cN) :
    ∃ B : ℝ, ∀ i, |W i-3*(D i+delta (e i))|≤B := by
  have hc := (toric_profile_continuous N delta hN hpos hd c9 cN).abs
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hc
  refine ⟨|toricProfile N delta c9 cN x|, fun i => ?_⟩
  rw [ninth_noether_identity (h i) (W i) (D i) (delta (e i)) _ c9 cN (hS i) (hNoether i)]
  exact hmax (hm i)
end ArithCoh.Parshin.PicardToricIntegration
