module

public import RequestProject.DRR.ModuleDet
public import Mathlib.RingTheory.Localization.BaseChange

public import RequestProject.DRR.LatticeChartCore

/-!
# Computing Steinitz classes through charts

A *chart* of a finitely generated module `M` over a Dedekind domain `R` (fraction field `K`) is an
injective `R`-linear map `j : M → V` into a finite-dimensional `K`-vector space whose image spans
`V`.  Then `K ⊗[R] M ≃ V` (`isBaseChange_of_chart`), and the Steinitz class of `M` is the class of the
determinant ideal of `range j` for any `K`-basis of `V` (`stClass_eq_detClass_of_chart`).

This is the tool to compute `stClass` and `modDet` on explicit modules; it is used for the
regression checks in `StExamples`.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.DRR


end ArithCoh.DRR
