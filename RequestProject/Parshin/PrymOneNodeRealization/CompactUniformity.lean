module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymOneNodeRealization

/-- Local parameter-neighborhood bounds yield one collar threshold and one
error constant on a fixed compact set. Neighborhood-wise bounds are explicit:
pointwise asymptotics alone would not suffice. This works for the quotient,
source or kernel logarithmic profile, without a global moduli bound. -/
theorem compact_log_profile_uniform {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (U : I → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) (threshold error : I → ℝ)
    (f : X → ℝ → ℝ) (exponent : ℝ)
    (hlocal : ∀ i x, x ∈ U i → ∀ L, threshold i ≤ L →
      |f x L - exponent * Real.log L| ≤ error i) :
    ∃ T B : ℝ, 0 ≤ T ∧ 0 ≤ B ∧ ∀ x ∈ K, ∀ L, T ≤ L →
      |f x L - exponent * Real.log L| ≤ B := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hopen hcover
  let T : ℝ := ∑ i ∈ s, |threshold i|
  let B : ℝ := ∑ i ∈ s, |error i|
  refine ⟨T,B,Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x hx L hL
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨his,hxu⟩ := Set.mem_iUnion.mp hi
  have ht : threshold i ≤ T := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (threshold j)) his)
  have hb : error i ≤ B := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (error j)) his)
  exact (hlocal i x hxu L (ht.trans hL)).trans hb

end ArithCoh.Parshin.PrymOneNodeRealization
