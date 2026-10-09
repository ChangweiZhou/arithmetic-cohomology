import RequestProject.Parshin.IterationTwentySeven.CompactNorm
import RequestProject.Parshin.IterationTwentySix.EpsilonCone

/-! Compact normalized edge boxes give a uniform upper bound for any finite
collection of continuous homogeneous graph functions. Actual epsilon and
contraction continuity are explicit premises, not constructed here. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentySix
variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G]

theorem homogeneous_linear_upper (F : (E → ℝ) → ℝ)
    (hc : ContinuousOn F (Set.Icc (0 : E → ℝ) 1))
    (hh : ∀ t x,0≤t → x∈nonnegativeCone → F (t • x)=t*F x)
    (hz : F 0=0) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈nonnegativeCone, |F x|≤C*(∑ e,x e) := by
  obtain ⟨C,hC,hbound⟩ := compact_abs_bound isCompact_Icc hc
  refine ⟨C,hC,?_⟩
  intro x hx
  let m := ∑ e,x e
  have hm : 0≤m := Finset.sum_nonneg (fun e _ => hx e)
  by_cases hm0 : m=0
  · have hx0 : x=0 := by
      funext e
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun e (_ : e∈Finset.univ) => hx e)).mp hm0 e (Finset.mem_univ e)
    simp [hx0,hz]
  · have hmp : 0<m := lt_of_le_of_ne hm (Ne.symm hm0)
    let y : E → ℝ := fun e => x e/m
    have hy : y∈Set.Icc (0 : E → ℝ) 1 := by
      constructor
      · intro e; exact div_nonneg (hx e) hm
      · intro e
        exact (div_le_one hmp).mpr (Finset.single_le_sum (fun f _ => hx f) (Finset.mem_univ e))
    have hyn : y∈nonnegativeCone := hy.1
    have hxy : m • y=x := by
      funext e
      change m*(x e/m)=x e
      field_simp
    have hs := hh m y hm hyn
    rw [hxy] at hs
    rw [hs,abs_mul,abs_of_nonneg hm]
    have hb := hbound y hy
    nlinarith

/-- A finite collection has one common constant; no Lean graph census is
assumed or advertised. Zero-length edges are included in the closed box. -/
theorem finite_graph_uniform_upper (F : G → (E → ℝ) → ℝ)
    (hc : ∀ g,ContinuousOn (F g) (Set.Icc (0 : E → ℝ) 1))
    (hh : ∀ g t x,0≤t → x∈nonnegativeCone → F g (t • x)=t*F g x)
    (hz : ∀ g,F g 0=0) :
    ∃ C : ℝ,0≤C ∧ ∀ g x,x∈nonnegativeCone → |F g x|≤C*(∑ e,x e) := by
  choose C hC hb using (fun g => homogeneous_linear_upper (F g) (hc g) (hh g) (hz g))
  refine ⟨∑ g,C g,Finset.sum_nonneg (fun g _ => hC g),?_⟩
  intro g x hx
  have hcg : C g≤∑ h,C h := Finset.single_le_sum (fun h _ => hC h) (Finset.mem_univ g)
  exact (hb g x hx).trans (mul_le_mul_of_nonneg_right hcg (Finset.sum_nonneg (fun e _ => hx e)))

end ArithCoh.Parshin.IterationTwentySeven
