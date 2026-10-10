module

public import RequestProject.Archimedean.ScalarLapAsm_Basic
public import RequestProject.Archimedean.ScalarLapAsm_ZeroMean
public import RequestProject.Archimedean.ScalarLapAsm_Ortho

/-!
# Scalar Laplacian: Mercer and assembly (thin)

This module completes the scalar-Laplacian stream:
1. `ScalarGreenMercer`: the Mercer expansion + Fubini hypothesis (the remaining
   analysis).
2. Assembly into `ArakelovGreenSpectralData`, discharging the old monolithic
   hypothesis `ArakelovGreenSpectralDataExists`.

The heavy lemmas live in the split files `ScalarLapAsm_Basic`,
`ScalarLapAsm_ZeroMean`, `ScalarLapAsm_Ortho`; this file only assembles.

No `sorry`/`admit`/`axiom`: the open analysis is explicit named hypotheses
(`ScalarGreenRegularity` is `Prop`-valued; `ScalarGreenMercer` bundles the
Green kernel data with its convergence properties), never proof gaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance asmPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance asmPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- Mercer expansion + Fubini interchange (the remaining analysis).

Given the spectral data (eigenvalues, continuous eigenfunctions), the Green
kernel is the Mercer sum and integration against it interchanges with the sum.
This is the hard analysis (hypothesis (c)): uniform convergence of the Mercer
series on the closed surface away from the diagonal, justifying Fubini.
-/
structure ScalarGreenMercer (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core) where
  green : {pq : ComplexRationalPoint C σ × ComplexRationalPoint C σ // pq.1 ≠ pq.2} → ℝ
  green_hasSum : ∀ (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q),
    HasSum (fun n => (coreResolution C σ core).eigval n *
      scalarEigfun C σ core reg n P *
      scalarEigfun C σ core reg n Q) (green ⟨(P, Q), hPQ⟩)
  green_kernel_integral : ∀ (P : ComplexRationalPoint C σ)
    (f : ComplexRationalPoint C σ → ℝ),
    Integrable f core.vol →
    HasSum (fun n => ∫ Q, (coreResolution C σ core).eigval n *
        scalarEigfun C σ core reg n P *
        scalarEigfun C σ core reg n Q * f Q ∂core.vol)
      (∫ Q, m5GreenExtend C σ green P Q * f Q ∂core.vol)

/-- Assembly: the core + regularity + Mercer give `ArakelovGreenSpectralData`. -/
noncomputable def scalarGreenSpectralData (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core)
    (mer : ScalarGreenMercer C σ core reg) :
    ArakelovGreenSpectralData C σ hSmooth :=
  { vol := core.vol,
    volFinite := core.volFinite,
    vol_mass_one := core.vol_mass_one,
    vol_pt_null := core.vol_pt_null,
    eigval := (coreResolution C σ core).eigval,
    eigval_pos := (coreResolution C σ core).pos,
    eigval_tendsto := (coreResolution C σ core).tendsto,
    eigfun := scalarEigfun C σ core reg,
    eigfun_cont := scalarEigfun_cont C σ core reg,
    eigfun_memLp := scalarEigfun_memLp C σ core reg,
    eigfun_orthonormal := scalarEigfun_orthonormal C σ core reg,
    eigfun_zero_mean := scalarEigfun_zero_mean C σ core reg,
    green := mer.green,
    green_hasSum := mer.green_hasSum,
    green_kernel_integral := mer.green_kernel_integral }

/-- The old monolithic hypothesis is discharged: it follows from the minimal
analytic core (`ScalarGreenOperatorCore`), elliptic regularity
(`ScalarGreenRegularity`), and Mercer convergence (`ScalarGreenMercer`).

Each of the three is a precise, named hypothesis — no `sorry`, no gaps.
-/
theorem scalarGreenSpectralDataExists_of_core
    (core : ScalarGreenOperatorCore C σ)
    (reg : ScalarGreenRegularity C σ core)
    (mer : ScalarGreenMercer C σ core reg) :
    Nonempty (ArakelovGreenSpectralData C σ hSmooth) :=
  ⟨scalarGreenSpectralData C σ hSmooth core reg mer⟩

end ArithCoh.Archimedean
