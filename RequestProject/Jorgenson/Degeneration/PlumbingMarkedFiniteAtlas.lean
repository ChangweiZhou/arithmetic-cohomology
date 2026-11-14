module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface

/-! # A finite base atlas containing both plumbing coordinates

The shared finite holomorphic atlas can be enlarged by the two fixed marked
charts. Compactness gives an initial finite atlas, so the marked indices and
maximal-atlas compatibility required by the sewing family are constructed.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

def markedBaseChart (B : BaseCharts X) (S : FiniteHolAtlas X) :
    S.ι ⊕ Fin 2 → OpenPartialHomeomorph X ℂ :=
  Sum.elim S.chart (fun j => if j = 0 then B.first else B.second)

theorem markedBaseChart_maximal (B : BaseCharts X) (S : FiniteHolAtlas X)
    (hS : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : S.ι ⊕ Fin 2) :
    markedBaseChart B S i ∈ complexGroupoid.maximalAtlas X := by
  cases i with
  | inl i => exact hS i
  | inr j =>
    by_cases hj : j = 0
    · simpa only [markedBaseChart, Sum.elim_inr, if_pos hj] using hfirst
    · simpa only [markedBaseChart, Sum.elim_inr, if_neg hj] using hsecond

def markedBaseAtlas (B : BaseCharts X) (S : FiniteHolAtlas X)
    (hS : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) : FiniteHolAtlas X where
  ι := S.ι ⊕ Fin 2
  fintype := by letI := S.fintype; infer_instance
  chart := markedBaseChart B S
  cover x := by
    obtain ⟨i, hi⟩ := S.cover x
    exact ⟨Sum.inl i, hi⟩
  holo i j := complexGroupoid.compatible_of_mem_maximalAtlas
    (markedBaseChart_maximal B S hS hfirst hsecond i)
    (markedBaseChart_maximal B S hS hfirst hsecond j)

@[simp] theorem markedBaseAtlas_first (B : BaseCharts X) (S : FiniteHolAtlas X)
    (hS : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    (markedBaseAtlas B S hS hfirst hsecond).chart (Sum.inr 0) = B.first := by
  simp [markedBaseAtlas, markedBaseChart]

@[simp] theorem markedBaseAtlas_second (B : BaseCharts X) (S : FiniteHolAtlas X)
    (hS : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    (markedBaseAtlas B S hS hfirst hsecond).chart (Sum.inr 1) = B.second := by
  simp [markedBaseAtlas, markedBaseChart]

theorem exists_markedBaseAtlas [CompactSpace X] [IsManifold complexModel ∞ X]
    (B : BaseCharts X) (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    ∃ S : FiniteHolAtlas X, (∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) ∧
      ∃ e₁ e₂ : S.ι, S.chart e₁ = B.first ∧ S.chart e₂ = B.second := by
  obtain ⟨S, hS⟩ := FiniteHolAtlas.ofCompactManifold (M := X)
  have hmax (i : S.ι) : S.chart i ∈ complexGroupoid.maximalAtlas X :=
    IsManifold.subset_maximalAtlas (I := complexModel) (n := ∞) (hS i)
  refine ⟨markedBaseAtlas B S hmax hfirst hsecond,
    markedBaseChart_maximal B S hmax hfirst hsecond, Sum.inr 0, Sum.inr 1, ?_, ?_⟩
  · exact markedBaseAtlas_first B S hmax hfirst hsecond
  · exact markedBaseAtlas_second B S hmax hfirst hsecond

end ArithCoh.Jorgenson.Degeneration.Plumbing
