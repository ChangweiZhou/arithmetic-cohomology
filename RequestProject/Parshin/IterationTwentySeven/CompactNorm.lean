import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Compactness supplies bounds on actual positive continuous real norm
functions. Identifying a norm with stable lattices or boundary thickness is
separate geometric data, not an axiom or an assumed numerical bound. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentySeven
variable {X : Type*} [TopologicalSpace X]

theorem compact_abs_bound {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hf : ContinuousOn f K) : ∃ C : ℝ, 0≤C ∧ ∀ x∈K, |f x|≤C := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image hf.abs
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)

theorem compact_positive_log_bound {K : Set X} (hK : IsCompact K)
    {norm : X → ℝ} (hc : ContinuousOn norm K) (hp : ∀ x∈K,0<norm x) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈K, |Real.log (norm x)|≤C := by
  apply compact_abs_bound hK
  exact hc.log (fun x hx => (hp x hx).ne')

/-- Positivity gives an actual uniform lower bound, not just pointwise
nonvanishing. Both the section and its norm must vary continuously. -/
theorem compact_positive_bounds {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {norm : X → ℝ} (hc : ContinuousOn norm K) (hp : ∀ x∈K,0<norm x) :
    ∃ m M : ℝ,0<m ∧ ∀ x∈K,m≤norm x ∧ norm x≤M := by
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc
  refine ⟨norm x,M,hp x hx,?_⟩
  intro y hy
  exact ⟨hmin hy,hM (Set.mem_image_of_mem _ hy)⟩

/-- A normalized extension order represents the same local correction after
any ramification degree, once the comparison equality is independently given. -/
theorem compact_normalized_order_bound {K : Set X} (hK : IsCompact K)
    {norm : X → ℝ} (hc : ContinuousOn norm K) (hp : ∀ x∈K,0<norm x)
    (order : X → ℝ) (ramification : X → ℝ) (logp : ℝ)
    (comparison : ∀ x∈K,order x*logp/ramification x = -Real.log (norm x)) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈K,|order x*logp/ramification x|≤C := by
  obtain ⟨C,hC,hbound⟩ := compact_positive_log_bound hK hc hp
  refine ⟨C,hC,?_⟩
  intro x hx
  rw [comparison x hx,abs_neg]
  exact hbound x hx

end ArithCoh.Parshin.IterationTwentySeven
