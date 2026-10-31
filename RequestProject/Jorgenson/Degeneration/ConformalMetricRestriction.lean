module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-! # Restricting a smooth conformal metric to an open subset

The metric coefficients are unchanged. The actual transition on the open
subset is a restriction of the original transition, so both its derivative
and the tensor transformation law are inherited by proof.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

open ArithCoh.Jorgenson.Degeneration.Plumbing

variable {M ι : Type*} [TopologicalSpace M]

def restrictionChart (c : ι → OpenPartialHomeomorph M ℂ) (U : Opens M) (hU : Nonempty U)
    (i : ι) : OpenPartialHomeomorph U ℂ := (c i).subtypeRestr hU

def AtlasMetric.restrict {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (U : Opens M) (hU : Nonempty U) : AtlasMetric (restrictionChart c U hU) where
  cover x := by
    obtain ⟨i, hi⟩ := A.cover (x : M)
    refine ⟨i, ?_⟩
    rw [restrictionChart, OpenPartialHomeomorph.subtypeRestr_source]
    exact hi
  holomorphic i j := by
    apply complexGroupoid.mem_of_eqOnSource
      (closedUnderRestriction' (A.holomorphic i j) ((c i).isOpen_inter_preimage_symm U.isOpen))
    exact (c i).subtypeRestr_symm_trans_subtypeRestr hU (c j)
  weight := A.weight
  smooth i := (A.smooth i).mono ((c i).subtypeRestr_target_subset hU)
  positive i z hz := A.positive i z ((c i).subtypeRestr_target_subset hU hz)
  transform i j z hz := by
    let T := transition c i j
    let R := transition (restrictionChart c U hU) i j
    let S := (c i).target ∩ (c i).symm ⁻¹' (U : Set M)
    have heq : R ≈ T.restr S := (c i).subtypeRestr_symm_trans_subtypeRestr hU (c j)
    have hr : z ∈ (T.restr S).source := by rw [← heq.1]; exact hz
    have ho : z ∈ T.source := by
      rw [OpenPartialHomeomorph.restr_source] at hr
      exact hr.1
    have hvalue : R z = T z := heq.2 hz
    have hev : (R : ℂ → ℂ) =ᶠ[𝓝 z] T := by
      filter_upwards [R.open_source.mem_nhds hz] with w hw
      exact heq.2 hw
    change A.weight i z = Complex.normSq (deriv R z) * A.weight j (R z)
    rw [hev.deriv_eq, hvalue]
    exact A.transform i j z ho

/-- A single global coordinate chart gives the expected conformal metric. -/
def oneChartMetric (e : OpenPartialHomeomorph M ℂ) (he : e.source = univ)
    (A : ℂ → ℝ) (hs : ContDiffOn ℝ ∞ A e.target)
    (hp : ∀ z ∈ e.target, 0 < A z) : AtlasMetric (fun _ : Unit => e) where
  cover p := ⟨(), by rw [he]; exact mem_univ _⟩
  holomorphic _ _ := symm_trans_mem_contDiffGroupoid e
  weight _ := A
  smooth _ := hs
  positive _ z hz := hp z hz
  transform _ _ z hz := by
    rw [transition_deriv_self (fun _ : Unit => e) () hz.1, Complex.normSq_one, one_mul]
    exact congrArg A (e.right_inv hz.1).symm

end ArithCoh.Jorgenson.Degeneration.Conformal
