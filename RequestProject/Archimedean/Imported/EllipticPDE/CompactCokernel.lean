/-
Released under the Apache 2.0 license; see upstream/LICENSE.
Project-local consequence of the imported EllipticPDE kernel and closed-range results.
-/
module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactFiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The genuine algebraic cokernel of one minus a compact Hilbert operator
is linearly equivalent to the kernel of its adjoint. -/
def IsCompactOperator.cokerOneSubEquivAdjointKer {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    (E ⧸ LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap) ≃ₗ[𝕜]
      LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap := by
  let N := LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap
  haveI : FiniteDimensional 𝕜 N := hK.adjoint.finiteDimensional_ker_one_sub
  have hrange := (1 - K).range_eq_orthogonal_ker_adjoint hK.isClosed_range_one_sub
  rw [ContinuousLinearMap.adjoint_one_sub] at hrange
  rw [hrange]
  exact Nᗮ.quotientEquivOfIsCompl N N.isCompl_orthogonal_of_hasOrthogonalProjection.symm

/-- The genuine cokernel of one minus a compact Hilbert operator is finite dimensional. -/
theorem IsCompactOperator.finiteDimensional_coker_one_sub {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    FiniteDimensional 𝕜 (E ⧸ LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap) := by
  haveI := hK.adjoint.finiteDimensional_ker_one_sub
  exact hK.cokerOneSubEquivAdjointKer.symm.finiteDimensional

/-- Cokernel dimension equals the adjoint-kernel dimension. -/
theorem IsCompactOperator.finrank_coker_one_sub_eq_adjoint_ker {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    Module.finrank 𝕜 (E ⧸ LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap) =
      Module.finrank 𝕜
        (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap) :=
  hK.cokerOneSubEquivAdjointKer.finrank_eq

