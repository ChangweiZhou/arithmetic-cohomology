module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChainExtension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.Clopen

/-! # Finite smooth chart chains on connected surfaces

The class reachable from a point by finitely many smooth coordinate segments
is open and closed. Local steps are straight segments in a chart ball. Thus
connectedness supplies actual finite chart arcs, with no path regularity input.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain

open ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M]

def Reachable (S : FiniteHolAtlas M) (x y : M) : Prop :=
  ∃ n : ℕ, ∃ C : ChartChain S n, C.start = x ∧ C.finish = y

def singleSegment (S : FiniteHolAtlas M) (i : S.ι) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) : ChartChain S 0 where
  index _ := i
  curve _ := γ
  smooth _ := hγ
  mem _ := hmem
  join k := Fin.elim0 k

theorem reachable_refl (S : FiniteHolAtlas M) (x : M) : Reachable S x x := by
  obtain ⟨i, hi⟩ := S.cover x
  let C := singleSegment S i (fun _ => S.chart i x) contDiff_const
    (fun _ _ => (S.chart i).map_source hi)
  refine ⟨0, C, ?_, ?_⟩ <;> exact (S.chart i).left_inv hi

theorem reachable_extend (S : FiniteHolAtlas M) {x y z : M} (hxy : Reachable S x y)
    (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)
    (hstart : (S.chart i).symm (γ 0) = y) (hfinish : (S.chart i).symm (γ 1) = z) :
    Reachable S x z := by
  obtain ⟨n, C, hCstart, hCfinish⟩ := hxy
  let hj := hCfinish.trans hstart.symm
  refine ⟨n + 1, C.appendSegment i γ hγ hmem hj, ?_, ?_⟩
  · simpa only [appendSegment_start] using hCstart
  · simpa only [appendSegment_finish] using hfinish

theorem reachable_extend_ball (S : FiniteHolAtlas M) (i : S.ι) (c : ℂ) (ε : ℝ)
    (hball : Metric.ball c ε ⊆ (S.chart i).target) {x y z : M}
    (hy : y ∈ (S.chart i).source ∩ (S.chart i) ⁻¹' Metric.ball c ε)
    (hz : z ∈ (S.chart i).source ∩ (S.chart i) ⁻¹' Metric.ball c ε)
    (hxy : Reachable S x y) : Reachable S x z := by
  let γ : ℝ → ℂ := fun t => S.chart i y + t • (S.chart i z - S.chart i y)
  have hγ : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target := by
    intro t ht
    apply hball
    exact (convex_ball c ε).add_smul_sub_mem hy.2 hz.2
      (by simpa only [uIcc_of_le zero_le_one] using ht)
  apply reachable_extend S hxy i γ hγ hmem
  · simpa only [γ, zero_smul, add_zero] using (S.chart i).left_inv hy.1
  · simpa only [γ, one_smul, add_sub_cancel] using (S.chart i).left_inv hz.1

/-- A chart ball permits a smooth extension in either direction between
any two points of its actual open preimage. -/
theorem local_step (S : FiniteHolAtlas M) (y : M) :
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ ∀ u ∈ U, ∀ v ∈ U, ∀ x,
      Reachable S x u → Reachable S x v := by
  obtain ⟨i, hi⟩ := S.cover y
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (S.chart i).open_target
    (S.chart i y) ((S.chart i).map_source hi)
  refine ⟨(S.chart i).source ∩ (S.chart i) ⁻¹' Metric.ball (S.chart i y) ε,
    (S.chart i).isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hi, Metric.mem_ball_self hε⟩, ?_⟩
  intro u hu v hv x hxu
  exact reachable_extend_ball S i _ ε hball hu hv hxu

theorem reachable_isOpen (S : FiniteHolAtlas M) (x : M) :
    IsOpen {y | Reachable S x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U, hU, hyU, hstep⟩ := local_step S y
  apply Filter.mem_of_superset (hU.mem_nhds hyU)
  intro z hz
  exact hstep y hyU z hz x hy

theorem reachable_compl_isOpen (S : FiniteHolAtlas M) (x : M) :
    IsOpen {y | ¬Reachable S x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U, hU, hyU, hstep⟩ := local_step S y
  apply Filter.mem_of_superset (hU.mem_nhds hyU)
  intro z hz hreach
  exact hy (hstep z hz y hyU x hreach)

/-- Every connected surface with this actual chart cover admits finite
piecewise smooth coordinate arcs between any two points. -/
theorem exists_between [PreconnectedSpace M] (S : FiniteHolAtlas M) (x y : M) :
    ∃ n : ℕ, ∃ C : ChartChain S n, C.start = x ∧ C.finish = y := by
  have hc : IsClopen {z | Reachable S x z} :=
    ⟨isOpen_compl_iff.mp (reachable_compl_isOpen S x), reachable_isOpen S x⟩
  have he := hc.eq_univ ⟨x, reachable_refl S x⟩
  have hy : y ∈ {z | Reachable S x z} := by rw [he]; exact mem_univ y
  exact hy

end ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain
