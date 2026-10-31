module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials
public import RequestProject.Jorgenson.Degeneration.ConformalMetricRestriction

/-! # Restricting the shared holomorphic surface and its differentials

The coefficient functions are unchanged, and their covector law transfers by
the proved equality of the actual restricted transition derivatives.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface Conformal Plumbing

universe u v
variable {M : Type u} [TopologicalSpace M]

def openAtlas (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U) : FiniteHolAtlas U where
  ι := S.ι
  fintype := S.fintype
  chart := restrictionChart S.chart U hU
  cover x := by
    obtain ⟨i, hi⟩ := S.cover (x : M)
    refine ⟨i, ?_⟩
    rw [restrictionChart, OpenPartialHomeomorph.subtypeRestr_source]
    exact hi
  holo i j := by
    apply complexGroupoid.mem_of_eqOnSource
      (closedUnderRestriction' (S.holo i j) ((S.chart i).isOpen_inter_preimage_symm U.isOpen))
    exact (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]

def restrict {S : FiniteHolAtlas M} (ω : Differential S E) (U : Opens M) (hU : Nonempty U) :
    Differential (openAtlas S U hU) E := by
  refine ⟨fun i z => coefficient ω i z, ?_, ?_⟩
  · intro i
    exact (coefficient_holomorphic ω i).mono ((S.chart i).subtypeRestr_target_subset hU)
  · intro i j z hz
    let T := transition S.chart i j
    let R := transition (openAtlas S U hU).chart i j
    let V := (S.chart i).target ∩ (S.chart i).symm ⁻¹' (U : Set M)
    have heq : R ≈ T.restr V :=
      (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)
    have hr : z ∈ (T.restr V).source := by rw [← heq.1]; exact hz
    have ho : z ∈ T.source := by
      rw [OpenPartialHomeomorph.restr_source] at hr
      exact hr.1
    have hev : (R : ℂ → ℂ) =ᶠ[𝓝 z] T := by
      filter_upwards [R.open_source.mem_nhds hz] with w hw
      exact heq.2 hw
    change coefficient ω i z = deriv R z • coefficient ω j (R z)
    rw [hev.deriv_eq, heq.2 hz]
    exact coefficient_transform ω i j ho

@[simp] theorem coefficient_restrict {S : FiniteHolAtlas M} (ω : Differential S E)
    (U : Opens M) (hU : Nonempty U) (i : S.ι) (z : ℂ) :
    coefficient (restrict ω U hU) i z = coefficient ω i z := rfl

end ArithCoh.Jorgenson.Degeneration.Differentials
