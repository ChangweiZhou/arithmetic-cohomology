import RequestProject.Parshin.PrymFixedModelRealization.CompactRational
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators
namespace ArithCoh.Parshin.PrymAllRational

/-- A compact atlas extracts one constant from locally bounded remainders.
No global uniformity is included among the hypotheses. -/
theorem compact_local_bound {X : Type*} [TopologicalSpace X]
    {K S : Set X} (hK : IsCompact K) (f : X → ℝ)
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ S → |f y| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, x ∈ S → |f x| ≤ C := by
  classical
  choose C hb using (fun x : K => hlocal x x.property)
  choose U hsub hopen hmem using (fun x : K => mem_nhds_iff.mp (hb x))
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨∑ x ∈ t, max (C x) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro x hx hs
  obtain ⟨i,hui⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hi,hui⟩ := Set.mem_iUnion.mp hui
  calc
    |f x| ≤ C i := hsub i hui hs
    _ ≤ max (C i) 0 := le_max_left _ _
    _ ≤ ∑ j ∈ t, max (C j) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) hi

/-- A local limit supplies a bound on the punctured smooth locus. -/
theorem local_bound_of_limit {X : Type*} [TopologicalSpace X]
    {S : Set X} {x : X} {f : X → ℝ} {r : ℝ}
    (hf : Tendsto f (𝓝[S] x) (𝓝 r)) :
    ∀ᶠ y in 𝓝 x, y ∈ S → |f y| ≤ |r|+1 := by
  have hd : ∀ᶠ y in 𝓝[S] x, |f y-r| < 1 := by
    simpa [Metric.mem_ball,Real.dist_eq] using
      hf.eventually (Metric.ball_mem_nhds r (by norm_num : (0:ℝ)<1))
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [hd] with y hy
  have ha := abs_add_le (f y-r) r
  have he : f y-r+r=f y := by ring
  rw [he] at ha
  linarith

/-- Smooth continuity plus continuously extending node remainders yields
one global bound, even though the smooth locus itself is noncompact. -/
theorem global_bound_from_extensions {X : Type*} [TopologicalSpace X]
    {K S : Set X} (hK : IsCompact K) (f : X → ℝ)
    (hcont : ContinuousOn f S)
    (hboundary : ∀ x ∈ K, x ∉ S → ∃ r : ℝ, Tendsto f (𝓝[S] x) (𝓝 r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, x ∈ S → |f x| ≤ C := by
  apply compact_local_bound hK f
  intro x hx
  by_cases hs : x ∈ S
  · exact ⟨|f x|+1,local_bound_of_limit (hcont x hs)⟩
  · obtain ⟨r,hr⟩ := hboundary x hx hs
    exact ⟨|r|+1,local_bound_of_limit hr⟩

/-- The two physical remainders are glued independently. Their local
continuous extensions are supplied by the standard degeneration and
period/frame realization; global constants are conclusions. -/
theorem global_hodge_delta_remainders {X : Type*} [TopologicalSpace X]
    {K S : Set X} (hK : IsCompact K) (phi delta L : X → ℝ)
    (hphi : ContinuousOn (fun x => phi x-(1/2:ℝ)*Real.log (L x)) S)
    (hdelta : ContinuousOn (fun x => delta x-(11/9:ℝ)*L x+6*Real.log (L x)) S)
    (hphiNode : ∀ x ∈ K, x ∉ S → ∃ r, Tendsto
      (fun y => phi y-(1/2:ℝ)*Real.log (L y)) (𝓝[S] x) (𝓝 r))
    (hdeltaNode : ∀ x ∈ K, x ∉ S → ∃ r, Tendsto
      (fun y => delta y-(11/9:ℝ)*L y+6*Real.log (L y)) (𝓝[S] x) (𝓝 r)) :
    ∃ Ch CF : ℝ, 0 ≤ Ch ∧ 0 ≤ CF ∧ ∀ x ∈ K, x ∈ S →
      |phi x-(1/2:ℝ)*Real.log (L x)| ≤ Ch ∧
      |delta x-((11/9:ℝ)*L x-6*Real.log (L x))| ≤ CF := by
  obtain ⟨Ch,hCh,hp⟩ := global_bound_from_extensions hK _ hphi hphiNode
  obtain ⟨CF,hCF,hd⟩ := global_bound_from_extensions hK _ hdelta hdeltaNode
  refine ⟨Ch,CF,hCh,hCF,?_⟩
  intro x hx hs
  refine ⟨hp x hx hs, ?_⟩
  convert hd x hx hs using 1 <;> congr 1 <;> ring
end ArithCoh.Parshin.PrymAllRational
