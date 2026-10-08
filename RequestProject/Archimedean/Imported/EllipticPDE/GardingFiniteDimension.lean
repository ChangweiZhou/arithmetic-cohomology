/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

/-
Modified for RequestProject on 2026-10-08: extracted the finite-dimensional
homogeneous-solution theorem into a separate module so the closed-range and
solvability producer does not depend on the additional compact-eigenspace port.
The theorem and proof retain the exact upstream mathematical hypotheses.
Source: https://github.com/alejandro-soto-franco/EllipticPDE
Commit: ae5e3390b889404f64f1a308f4934c72c60556d9
Original: lean/EllipticPdes/Fredholm/GardingForm.lean, lines 193–197.
The exact upstream source and Apache 2.0 license are retained in upstream/.
-/

module

public import RequestProject.Archimedean.Imported.EllipticPDE.GardingSolvability
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactFiniteDimension

@[expose] public noncomputable section

namespace EllipticPdes.GardingForm

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (G : GardingForm V L)

/-- The homogeneous solution space is finite dimensional when the embedding is compact. -/
theorem finiteDimensional_solSpace (hK : IsCompactOperator G.opK) :
    FiniteDimensional ℝ G.solSpace := by
  rw [solSpace_eq_eigenspace]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hK 1 one_ne_zero

end EllipticPdes.GardingForm
