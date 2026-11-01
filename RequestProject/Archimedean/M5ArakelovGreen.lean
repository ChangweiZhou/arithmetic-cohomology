module

public import RequestProject.Archimedean.ComplexFibreLineMetricPairing
public import RequestProject.Archimedean.AlgebraicFibres

/-!
# Arakelov Green data as named analytic input (M5)

Packages the Arakelov Green function g(P,Q) on the compact Riemann surface
X_σ(ℂ) as an explicit named input, with its defining properties:
- symmetry: g(P,Q) = g(Q,P),
- defining equation (weak form): g inverts the Arakelov Laplacian on
  mean-zero functions, i.e. ∂∂̄_Q g(P,Q) = μ_Ar − δ_P as currents,
- normalization: ∫ g(P,·) μ_Ar = 0.

The full PDE construction from the Laplacian resolvent (Stage 1B) is future
work; this records exactly what the metric constructions (Arakelov metric on
ω, Deligne-pairing metric, δ_F) depend on. No Quillen metric is used
(decision A).

The Green function has a logarithmic singularity on the diagonal; it is
defined here on ordered pairs of distinct ℂ-points and extended by zero on
the diagonal for integration (a μ_Ar-null set).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology
open Classical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance m5GreenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance m5GreenPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- The Green function extended by zero on the diagonal, for integration. -/
def m5GreenExtend
    (green : {pq : ComplexRationalPoint C σ × ComplexRationalPoint C σ // pq.1 ≠ pq.2} → ℝ)
    (P Q : ComplexRationalPoint C σ) : ℝ :=
  if h : P ≠ Q then green ⟨(P, Q), h⟩ else 0

/-- Arakelov Green data (named analytic input).

The Green function g(P,Q), the Arakelov volume form μ_Ar (a probability
measure), and the Hermitian metric on L induced by g (the Arakelov metric).
The defining PDE ∂∂̄g = μ_Ar − δ_P is recorded here through its usable
consequences (symmetry, zero mean); the full current-theoretic formulation
is Stage 1B future work. -/
structure M5ArakelovGreenData where
  /-- The Arakelov volume form, as a probability measure on ℂ-points. -/
  vol : MeasureTheory.Measure (ComplexRationalPoint C σ)
  [volFinite : MeasureTheory.IsFiniteMeasure vol]
  /-- Total mass one. -/
  vol_mass_one : vol Set.univ = 1
  /-- The Green function on ordered pairs of distinct points. -/
  green : {pq : ComplexRationalPoint C σ × ComplexRationalPoint C σ // pq.1 ≠ pq.2} → ℝ
  /-- Symmetry of the Green function. -/
  green_symm : ∀ (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) (hQP : Q ≠ P),
    green ⟨(Q, P), hQP⟩ = green ⟨(P, Q), hPQ⟩
  /-- Normalization: zero mean against the volume form. -/
  green_mean_zero : ∀ P : ComplexRationalPoint C σ,
    ∫ Q, m5GreenExtend C σ green P Q ∂vol = 0
  /-- The Hermitian metric on L induced by the Green function
  (the Arakelov metric). -/
  metric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L

/-- The Green function is symmetric as an extended function off the diagonal. -/
theorem m5GreenExtend_symm (G : M5ArakelovGreenData C σ hSmooth L)
    (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) :
    m5GreenExtend C σ G.green P Q = m5GreenExtend C σ G.green Q P := by
  simp only [m5GreenExtend, dif_pos hPQ, dif_pos (Ne.symm hPQ)]
  exact (G.green_symm P Q hPQ (Ne.symm hPQ)).symm

/-- The extended Green function vanishes on the diagonal. -/
theorem m5GreenExtend_diag (G : M5ArakelovGreenData C σ hSmooth L)
    (P : ComplexRationalPoint C σ) :
    m5GreenExtend C σ G.green P P = 0 := by
  simp only [m5GreenExtend, dif_neg (fun h : P ≠ P => h rfl)]

end ArithCoh.Archimedean
