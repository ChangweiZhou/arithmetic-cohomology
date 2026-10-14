module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexClosed
public import RequestProject.Jorgenson.ForwardSquareSpectralZetaDirichletCore
public import RequestProject.Jorgenson.ForwardSquareOriginalSpectralDeterminantEtaCore

/-! New integration on the ORIGINAL square complex quotient. The operator is
still the closure of its actual C2 differential graph. This file specializes
its constructed complete geometric basis, proves the actual basis-domain
and action facts, and attaches the existing positive-spectrum continuation
and eta determinant. No operator, zeta function or determinant is redefined.
UNCOMPILED integration candidate; exact checking is tracked separately. -/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open ArithCoh.Jorgenson.ForwardSquareEpstein

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance squareGeometricCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
local instance squareGeometricQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance squareGeometricQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

/-- The literal square geometric C2-closure operator has the existing
complete geometric basis and exactly the original 4*pi^2 spectrum. -/
theorem squareComplexClosedLaplacian_eq_diagonal :
    flatComplexClosedLaplacian 0 1 one_ne_zero =
      diagonalOperator (flatComplexFourierBasis 0 1 one_ne_zero)
        (fun k => (squareEigenvalue k : ℂ)) := by
  simpa only [squareEigenvalue] using
    flatComplexClosedLaplacian_eq_diagonal 0 1 one_ne_zero

/-- Every vector in that actual complete basis is an eigenpair in the
original geometric operator graph. -/
theorem squareComplexClosedLaplacian_basis_mem_graph (k : FlatTorusFrequency) :
    (flatComplexFourierBasis 0 1 one_ne_zero k,
      (squareEigenvalue k : ℂ) • flatComplexFourierBasis 0 1 one_ne_zero k) ∈
        (flatComplexClosedLaplacian 0 1 one_ne_zero).graph := by
  rw [squareComplexClosedLaplacian_eq_diagonal, diagonalOperator_graph]
  exact diagonalGraph_basis_pair _ _ k

theorem squareComplexClosedLaplacian_basis_mem_domain (k : FlatTorusFrequency) :
    flatComplexFourierBasis 0 1 one_ne_zero k ∈
      (flatComplexClosedLaplacian 0 1 one_ne_zero).domain :=
  LinearPMap.mem_domain_of_mem_graph (squareComplexClosedLaplacian_basis_mem_graph k)

/-- The original partial operator acts by the computed eigenvalue, on its
proved domain rather than on a supplied eigenvector-domain premise. -/
theorem squareComplexClosedLaplacian_basis_apply (k : FlatTorusFrequency) :
    (flatComplexClosedLaplacian 0 1 one_ne_zero)
      ⟨flatComplexFourierBasis 0 1 one_ne_zero k,
        squareComplexClosedLaplacian_basis_mem_domain k⟩ =
      (squareEigenvalue k : ℂ) • flatComplexFourierBasis 0 1 one_ne_zero k := by
  exact (flatComplexClosedLaplacian 0 1 one_ne_zero).mem_graph_snd_inj
    ((flatComplexClosedLaplacian 0 1 one_ne_zero).mem_graph
      ⟨flatComplexFourierBasis 0 1 one_ne_zero k,
        squareComplexClosedLaplacian_basis_mem_domain k⟩)
    (squareComplexClosedLaplacian_basis_mem_graph k) rfl

/-- Nonvanishing of each actual basis vector makes the sole zero action
exactly the literal zero frequency. -/
theorem squareComplexClosedLaplacian_basis_zero_iff (k : FlatTorusFrequency) :
    (flatComplexClosedLaplacian 0 1 one_ne_zero)
      ⟨flatComplexFourierBasis 0 1 one_ne_zero k,
        squareComplexClosedLaplacian_basis_mem_domain k⟩ = 0 ↔ k = 0 := by
  rw [squareComplexClosedLaplacian_basis_apply, smul_eq_zero,
    or_iff_left ((flatComplexFourierBasis 0 1 one_ne_zero).orthonormal.ne_zero k),
    Complex.ofReal_eq_zero]
  exact flatTorusFrequencyEigenvalue_zero_iff 0 1 one_ne_zero k

/-- Original square geometric scalar spectral anchor. All geometric,
zero-mode, convergence, continuation and eta assertions are proved on the
literal existing objects; no spectral or eta identity is an input. -/
theorem squareComplexClosedLaplacian_spectralAnchor :
    (flatComplexClosedLaplacian 0 1 one_ne_zero =
      diagonalOperator (flatComplexFourierBasis 0 1 one_ne_zero)
        (fun k => (squareEigenvalue k : ℂ))) ∧
    (∀ k : FlatTorusFrequency,
      (flatComplexFourierBasis 0 1 one_ne_zero k,
        (squareEigenvalue k : ℂ) • flatComplexFourierBasis 0 1 one_ne_zero k) ∈
          (flatComplexClosedLaplacian 0 1 one_ne_zero).graph) ∧
    (∀ k : FlatTorusFrequency,
      (flatComplexClosedLaplacian 0 1 one_ne_zero)
        ⟨flatComplexFourierBasis 0 1 one_ne_zero k,
          squareComplexClosedLaplacian_basis_mem_domain k⟩ = 0 ↔ k = 0) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun k : PositiveIndex squareEigenvalue =>
        (squareEigenvalue k.val : ℂ) ^ (-s)) (squareRegularizedZeta s)) ∧
    (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ squareRegularizedZeta s) ∧
    squareRegularizedZeta 0 = -1 ∧
    deriv squareRegularizedZeta 0 =
      -4 * ((Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ) ∧
    squareZetaRegularizedDeterminant =
      (((‖ModularForm.eta Complex.I‖ : ℝ) ^ 4) : ℂ) := by
  refine ⟨squareComplexClosedLaplacian_eq_diagonal,
    squareComplexClosedLaplacian_basis_mem_graph,
    squareComplexClosedLaplacian_basis_zero_iff, ?_, ?_,
    squareRegularizedZeta_zero, squareRegularizedZeta_deriv_zero_eq_eta,
    squareZetaRegularizedDeterminant_eq_eta⟩
  · intro s hs
    exact squareRegularizedZeta_hasSum hs
  · intro s hs
    exact squareRegularizedZeta_differentiableAt hs

end ArithCoh.Jorgenson.ForwardFlatTorus
