module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneEigenbasis
public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface

/-!
# Exact positive spectral-index and series comparison

The normalized actual degree-one Hilbert basis of the closed Dolbeault
range is indexed by nonfixed degree-zero resolvent modes `mu_i != 1`.
The existing genuine degree-zero spectral zeta and positive heat trace
are indexed by `lambda_i != 0`, where
`lambda_i = (Re mu_i)^(-1)-1`.

These are *provably the same indices*, with the same eigenvalues and
multiplicities. This file gives the exact equivalence and resulting
reindexing of the positive heat and complex Dirichlet series.

The identities are between numerical series; they do not, by themselves,
prove that the heat operator of the original unbounded TT* has been
constructed or that the full degree-one heat trace is finite.
No harmonic, GAGA, Bott-Chern, Quillen or Mumford input is added.

DRAFT: requires the preceding uncompiled Lean proofs and focused checking.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance positiveOneSeriesPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "J" => {i : I // i.1 ≠ 1}

/-- A positive Laplacian index cannot be a fixed (`mu=1`) mode. -/
theorem complexFibreIntegratedPositiveIndex_nonfixed
    (i : HeatZetaBridge.PositiveIndex ev) : i.val.1 ≠ 1 := by
  intro h
  apply i.property
  simp [complexFibreIntegratedResolventBasisLaplacianEigenvalue, h]

/-- Exact identification of the genuine positive degree-one eigenbasis
indices and the already used positive indices of degree-zero spectral zeta. -/
def complexFibreIntegratedPositiveOneIndexEquiv :
    J ≃ HeatZetaBridge.PositiveIndex ev where
  toFun i := ⟨i.val,
    (complexFibreIntegratedNonfixedBasis_laplacian_pos
      C σ hSmooth L P A H i).ne'⟩
  invFun i := ⟨i.val,
    complexFibreIntegratedPositiveIndex_nonfixed C σ hSmooth L P A H i⟩
  left_inv i := Subtype.ext rfl
  right_inv i := Subtype.ext rfl

@[simp] theorem complexFibreIntegratedPositiveOneIndexEquiv_val (i : J) :
    (complexFibreIntegratedPositiveOneIndexEquiv C σ hSmooth L P A H i).val = i.val := rfl

/-- Positive real heat sums are identical term for term after this
actual index equivalence; no hypothetical heat operator is used. -/
theorem complexFibreIntegratedPositiveOneHeatSeries_eq (t : ℝ) :
    (∑' i : J, Real.exp (-t * ev i.val)) =
      ∑' i : HeatZetaBridge.PositiveIndex ev, Real.exp (-t * ev i.val) := by
  let e := complexFibreIntegratedPositiveOneIndexEquiv C σ hSmooth L P A H
  calc
    _ = ∑' i : J, Real.exp (-t * ev (e i).val) := by
      apply tsum_congr
      intro i
      rfl
    _ = ∑' i : HeatZetaBridge.PositiveIndex ev,
          Real.exp (-t * ev i.val) :=
      e.tsum_eq (fun i : HeatZetaBridge.PositiveIndex ev => Real.exp (-t * ev i.val))

/-- The same index equivalence identifies the complex positive Dirichlet
series used in the constructed spectral zeta. -/
theorem complexFibreIntegratedPositiveOneDirichletSeries_eq (s : ℂ) :
    (∑' i : J, (ev i.val : ℂ) ^ (-s)) =
      ∑' i : HeatZetaBridge.PositiveIndex ev, (ev i.val : ℂ) ^ (-s) := by
  let e := complexFibreIntegratedPositiveOneIndexEquiv C σ hSmooth L P A H
  calc
    _ = ∑' i : J, (ev (e i).val : ℂ) ^ (-s) := by
      apply tsum_congr
      intro i
      rfl
    _ = ∑' i : HeatZetaBridge.PositiveIndex ev,
          (ev i.val : ℂ) ^ (-s) :=
      e.tsum_eq (fun i : HeatZetaBridge.PositiveIndex ev => (ev i.val : ℂ) ^ (-s))

end ArithCoh.Archimedean
