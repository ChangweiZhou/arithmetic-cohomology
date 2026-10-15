module

public import RequestProject.Archimedean.QuillenHeatZeta_Lemma4
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Heat-trace expansion — definitions

The precise classical input for the small-time heat-trace expansion:
the Minakshisundaram–Pleijel local heat-kernel expansion with uniform
remainder, plus the diagonal trace identity. Everything downstream
(global expansion, Mellin transform, zeta continuation) is PROVED from
this data — the local expansion itself is the named classical theorem.

Refs: Minakshisundaram–Pleijel, "Some properties of the eigenfunctions
of the Laplace-operator on Riemannian manifolds", Canad. J. Math. 1
(1949), 242–256; Rosenberg, "The Laplacian on a Riemannian Manifold",
LMS-ST 31, CUP 1997, Theorem 1.5.4; Gilkey, "Invariance Theory, the
Heat Equation, and the Atiyah–Singer Index Theorem", Ch. 1.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section MPData

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Minakshisundaram–Pleijel data (PRECISE named classical input).

For the Hodge Laplacian on a compact Riemann surface `X` (modelled as a
finite measure space `(α, μ)`), the diagonal heat kernel `K(t,x)` admits,
for every `N`, the uniform small-time expansion
  `K(t,x) = t⁻¹ Σ_{k<N} u_k(x) t^k + R_N(t,x)`,
  `|R_N(t,x)| ≤ C_N t^{N-1}` for `0 < t ≤ 1`, uniformly in `x`,
and the heat trace is the integral of the diagonal kernel
(Mercer/diagonal trace identity). -/
structure HeatKernelMPData (D : VariationalEigenData emb B) (H : HeatTraceData D)
    (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] where
  K : ℝ → α → ℝ
  u : ℕ → α → ℝ
  K_aesm : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (K t) μ
  u_aesm : ∀ k, AEStronglyMeasurable (u k) μ
  u_int : ∀ k, Integrable (u k) μ
  trace_eq : ∀ t : ℝ, 0 < t → H.theta t = ∫ x, K t x ∂μ
  mp_uniform : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ∈ Set.Ioc 0 1 → ∀ x : α,
    |K t x - t⁻¹ * ∑ k ∈ Finset.range N, u k x * t ^ k| ≤ C * t ^ ((N : ℝ) - 1)

/-- Integrated Seeley–DeWitt coefficients `a_k = ∫_X u_k dvol`. -/
def HeatKernelMPData.mpCoeff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {D : VariationalEigenData emb B} {H : HeatTraceData D}
    (K : HeatKernelMPData D H α μ) (k : ℕ) : ℝ :=
  ∫ x, K.u k x ∂μ

end MPData

end ArithCoh.Archimedean
