module

public import RequestProject.Jorgenson.ForwardFlatTorusSpinHeatSummabilityCore
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact original pair/Fin2 heat reindexing donor only. The literal heat
series and unconditional index-equivalence identity are preserved. No cover
or holonomy declaration is introduced. UNCOMPILED source proposal. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual full Fourier scalar/spin heat sum indexed by pairs of
integers. This differs from the original closed-torus spin heat
only by the canonical Fin 2 frequency index equivalence. -/
def pairedOriginalSpinHeat (a b t : ℝ) (ε δ : Bool) : ℝ :=
  ∑' p : ℤ × ℤ,
    Real.exp (-t * spinHalfEigenvalue a b ε δ p.1 p.2)

theorem pairedOriginalSpinHeat_eq_original (a b t : ℝ)
    (ε δ : Bool) :
    pairedOriginalSpinHeat a b t ε δ =
      spinHalfFourierHeat a b ε δ t := by
  unfold pairedOriginalSpinHeat spinHalfFourierHeat
  have h := (finTwoArrowEquiv ℤ).tsum_eq
    (fun p : ℤ × ℤ =>
      Real.exp (-t * spinHalfEigenvalue a b ε δ p.1 p.2))
  simpa only [spinHalfIndexEigenvalue,
    finTwoArrowEquiv_apply] using h.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
