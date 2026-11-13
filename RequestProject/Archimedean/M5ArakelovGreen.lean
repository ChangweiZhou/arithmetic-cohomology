module

public import RequestProject.Archimedean.ComplexFibreLineMetricPairing
public import RequestProject.Archimedean.AlgebraicFibres

/-!
# Arakelov Green data as named analytic input (M5)

Packages an off-diagonal additive inverse-kernel input on X_σ(ℂ),
with symmetry and zero mean against a supplied probability measure.
The record does NOT encode the scalar Green PDE, its principal-symbol
normalization, a logarithmic pole, or the canonical probability measure.
Those identifications require independent analytic/geometric proofs.

The M5 spectral constructor uses the positive inverse convention.
Its conversion to Faltings's additive log is -g, its multiplicative factor
is exp(-g), and the corresponding Jorgenson--Kramer additive expression
is 2g. M5GreenConvention proves these algebraic conversion identities.
They do not identify arbitrary spectral data with a geometric Green PDE.

`vol` is the normalization measure. In a Faltings realization it must be
identified with the canonical probability measure μ_can, which is distinct
from the residual Arakelov area form μ_Ar. A chosen probability measure
is not such an identification.

`metric` is a separately supplied smooth coefficient metric. The record
contains no theorem relating it to the Green kernel or a diagonal residue.

The zero diagonal of m5GreenExtend is only an integration representative.
It is neither the singular kernel's diagonal value nor its regular part.
In particular exp(-m5GreenExtend P P)=1, whereas the multiplicative Green
factor is extended by zero at P=P. These extensions cannot be interchanged
in point evaluations or repeated-point insertion.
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

/-- Symmetric zero-mean additive kernel data with a supplied probability
measure and an independent coefficient metric. The legacy name is retained
for compatibility; scalar PDE, canonical measure, pole normalization and
metric compatibility are not fields of this record. -/
structure M5ArakelovGreenData where
  /-- The supplied normalization probability measure on ℂ-points. -/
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
  /-- A separately supplied Hermitian coefficient metric on L; no
  compatibility with the Green function is asserted by this field. -/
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
