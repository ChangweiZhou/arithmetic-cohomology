module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentialGluing
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains

/-! # Restrict arbitrary global covectors to the actual open-cover pieces -/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface Conformal Plumbing

universe u v w
variable {X : Type u} {Y : Type v} {M : Type (max u v)}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
variable {f : X → M} {g : Y → M}
variable (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
variable (SX : FiniteHolAtlas X) (SY : FiniteHolAtlas Y)
variable (hcover : ∀ p : M, (∃ x, f x = p) ∨ ∃ y, g y = p)
variable (hhol : ∀ i j, transition (liftedChart hf hg SX.chart SY.chart) i j ∈ complexGroupoid)
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

def restrictGluedLeft (ω : Differential (gluedAtlas hf hg SX SY hcover hhol) E) :
    Differential SX E := by
  refine ⟨fun i z => coefficient ω (Sum.inl i) z, ?_, ?_⟩
  · intro i
    exact coefficient_holomorphic ω (Sum.inl i)
  · intro i j z hz
    have hc := coefficient_transform ω (Sum.inl i) (Sum.inl j) (z := z)
    simp only [gluedAtlas, transition, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_trans] at hc
    exact hc hz

@[simp] theorem restrictGluedLeft_coefficient
    (ω : Differential (gluedAtlas hf hg SX SY hcover hhol) E) (i : SX.ι) (z : ℂ) :
    coefficient (restrictGluedLeft hf hg SX SY hcover hhol ω) i z =
      coefficient ω (Sum.inl i) z := rfl

end ArithCoh.Jorgenson.Degeneration.Differentials
