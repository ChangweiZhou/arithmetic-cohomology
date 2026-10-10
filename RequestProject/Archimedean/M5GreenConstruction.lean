module

public import RequestProject.Archimedean.M5ArakelovGreen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Arakelov Green function from Laplacian spectral data (M5B / Stage 1B)

This module discharges the named analytic input `M5ArakelovGreenData`:
starting from the spectral resolution of the Arakelov Laplacian on the
closed Riemann surface `X_σ(ℂ)`, we define the Green function by its
eigenfunction expansion, and PROVE symmetry, the zero-mean normalization,
and the inversion property (the usable form of `∂∂̄g = μ_Ar − δ_P`).

## Mathematical design

The Arakelov Laplacian `Δ` (scalar, on functions) has discrete spectrum
`0 = λ₀ < λ₁ ≤ λ₂ ≤ … → ∞` with orthonormal eigenfunctions.  The Green
operator `G = Δ⁻¹` on mean-zero functions has eigenvalues `μₙ = 1/λₙ → 0`
and the same eigenfunctions.  The Green kernel is
  `g(P,Q) = ∑ₙ μₙ φₙ(P) φₙ(Q)`.
Then:
- symmetry is termwise (`μₙ φₙ(P) φₙ(Q) = μₙ φₙ(Q) φₙ(P)`),
- zero mean follows from `∫ φₙ = 0` for all `n` (each `φₙ ⊥ constants`),
- inversion `∫ g(P,Q) φₙ(Q) dμ(Q) = μₙ φₙ(P)` follows from orthonormality.

## What is proved vs assumed

PROVED (from the spectral data): the Green kernel is well-defined off the
diagonal, symmetric, has zero mean, inverts the spectral Laplacian on
eigenfunctions, and assembles into `M5ArakelovGreenData`.

ASSUMED (one named hypothesis `ArakelovGreenSpectralDataExists`): that the
actual Arakelov Laplacian on the closed surface admits such spectral data.
This packages the genuinely analytic content:
(a) the scalar-Laplacian weak resolvent on the closed surface is compact,
    self-adjoint, positive (the repo proves this pattern for the Dolbeault
    resolvent; the scalar case is the analytic input),
(b) eigenfunction regularity (continuous representatives),
(c) Mercer-type kernel convergence justifying the Fubini interchange.
The L² spectral pattern itself (discrete spectrum, dense eigenspaces) is
proved available in `M5ResolventPort.lean` via the ported compact-operator
theory.  No `sorry`/`admit`/`axiom` anywhere: the open analysis is an
explicit `Prop`-valued hypothesis, not a proof gap.

Reference for the ported theory: alejandro-soto-franco/EllipticPDE
(Spectrum/CompactSpectrum.lean, Fredholm/*), used read-only; the port is
native to our Lean 4.28.0 / Mathlib (no dependency possible: EllipticPDE
pins Lean v4.35.0-rc3).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5bGreenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance m5bGreenPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- Spectral data for the Arakelov Laplacian's Green operator.

Packages everything the Green-kernel construction needs.  The Green
operator `G = Δ⁻¹` (on mean-zero functions) is compact, self-adjoint,
positive; `μₙ > 0` are its eigenvalues (`μₙ → 0`), `φₙ` a continuous
orthonormal eigenbasis of `(constants)ᗮ` in `L²(vol)`.
-/
structure ArakelovGreenSpectralData (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) where
  /-- The Arakelov volume form as a probability measure. -/
  vol : MeasureTheory.Measure (ComplexRationalPoint C σ)
  [volFinite : MeasureTheory.IsFiniteMeasure vol]
  /-- Total mass one. -/
  vol_mass_one : vol Set.univ = 1
  /-- Points are null (the diagonal is negligible for integration). -/
  vol_pt_null : ∀ P : ComplexRationalPoint C σ, vol {P} = 0
  /-- Green-operator eigenvalues: positive, tending to zero. -/
  eigval : ℕ → ℝ
  eigval_pos : ∀ n, 0 < eigval n
  eigval_tendsto : Filter.Tendsto eigval Filter.atTop (nhds 0)
  /-- Continuous eigenfunctions (pointwise evaluable). -/
  eigfun : ℕ → (ComplexRationalPoint C σ → ℝ)
  eigfun_cont : ∀ n, Continuous (eigfun n)
  /-- Eigenfunctions are `L²`. -/
  eigfun_memLp : ∀ n, MemLp (eigfun n) 2 vol
  /-- Orthonormality in `L²(vol)`. -/
  eigfun_orthonormal : ∀ m n,
    ∫ x, eigfun m x * eigfun n x ∂vol = if m = n then 1 else 0
  /-- Each eigenfunction has zero mean (orthogonal to constants). -/
  eigfun_zero_mean : ∀ n, ∫ x, eigfun n x ∂vol = 0
  /-- The Green kernel on distinct pairs. -/
  green : {pq : ComplexRationalPoint C σ × ComplexRationalPoint C σ // pq.1 ≠ pq.2} → ℝ
  /-- The kernel is the eigenfunction sum (Mercer expansion). -/
  green_hasSum : ∀ (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q),
    HasSum (fun n => eigval n * eigfun n P * eigfun n Q) (green ⟨(P, Q), hPQ⟩)
  /-- Fubini for the kernel (the analytic core): integrating the kernel
      against a test function interchanges with the eigenfunction sum.
      This encodes the Mercer-type convergence justifying the interchange. -/
  green_kernel_integral : ∀ (P : ComplexRationalPoint C σ) (f : ComplexRationalPoint C σ → ℝ),
    Integrable f vol →
    HasSum (fun n => ∫ Q, eigval n * eigfun n P * eigfun n Q * f Q ∂vol)
      (∫ Q, m5GreenExtend C σ green P Q * f Q ∂vol)

namespace ArakelovGreenSpectralData

variable {C σ hSmooth} (D : ArakelovGreenSpectralData C σ hSmooth)

/-- Integrability of eigenfunctions (from `L²`). -/
theorem eigfun_integrable (n : ℕ) : Integrable (D.eigfun n) D.vol := by
  haveI := D.volFinite
  exact (D.eigfun_memLp n).integrable (by norm_num)

/-- Integrability of eigenfunction products. -/
theorem eigfun_mul_integrable (m n : ℕ) :
    Integrable (fun x => D.eigfun m x * D.eigfun n x) D.vol := by
  haveI := D.volFinite
  have h := ((D.eigfun_memLp m).mul (D.eigfun_memLp n)).integrable le_rfl
  rw [mul_comm] at h
  exact h

/-- The Green kernel is symmetric: `g(P,Q) = g(Q,P)`.
    Proof: both sides are the sum of the same termwise-symmetric series,
    so `HasSum.unique` applies. -/
theorem green_symm (P Q : ComplexRationalPoint C σ) (hPQ : P ≠ Q) (hQP : Q ≠ P) :
    D.green ⟨(Q, P), hQP⟩ = D.green ⟨(P, Q), hPQ⟩ := by
  have h1 := D.green_hasSum P Q hPQ
  have h2 := D.green_hasSum Q P hQP
  have heq : (fun n => D.eigval n * D.eigfun n Q * D.eigfun n P)
      = (fun n => D.eigval n * D.eigfun n P * D.eigfun n Q) := by
    funext n; ring
  rw [heq] at h2
  exact h2.unique h1

/-- The Green kernel has zero mean in the second variable.
    Proof: integrate termwise (Fubini hypothesis); each eigenfunction has
    zero mean, so every term vanishes. -/
theorem green_zero_mean (P : ComplexRationalPoint C σ) :
    ∫ Q, m5GreenExtend C σ D.green P Q ∂D.vol = 0 := by
  haveI := D.volFinite
  have hInt : Integrable (fun _ : ComplexRationalPoint C σ => (1 : ℝ)) D.vol :=
    integrable_const 1
  have h := D.green_kernel_integral P 1 hInt
  simp only [Pi.one_apply, mul_one] at h
  have hterm : ∀ n : ℕ,
      ∫ Q, D.eigval n * D.eigfun n P * D.eigfun n Q ∂D.vol = 0 := by
    intro n
    have h1 : (fun Q : ComplexRationalPoint C σ =>
        D.eigval n * D.eigfun n P * D.eigfun n Q)
        = (fun Q => (D.eigval n * D.eigfun n P) * D.eigfun n Q) := by
      funext Q; ring
    calc ∫ Q, D.eigval n * D.eigfun n P * D.eigfun n Q ∂D.vol
        = (D.eigval n * D.eigfun n P) * ∫ Q, D.eigfun n Q ∂D.vol := by
          rw [h1]; exact integral_const_mul _ _
      _ = 0 := by rw [D.eigfun_zero_mean n]; ring
  simp_rw [hterm] at h
  exact h.unique hasSum_zero

/-- Inversion on eigenfunctions: integrating the kernel against `φₘ`
    returns `μₘ • φₘ`.  This is the usable form of `∂∂̄g = μ_Ar − δ_P`:
    the Green operator inverts the (spectral) Laplacian on eigenfunctions.
    Proof: integrate termwise (Fubini); orthonormality collapses the sum. -/
theorem green_inversion (m : ℕ) (P : ComplexRationalPoint C σ) :
    ∫ Q, m5GreenExtend C σ D.green P Q * D.eigfun m Q ∂D.vol
      = D.eigval m * D.eigfun m P := by
  haveI := D.volFinite
  have hfm : Integrable (D.eigfun m) D.vol := D.eigfun_integrable m
  have h := D.green_kernel_integral P (D.eigfun m) hfm
  have hterm : ∀ n : ℕ,
      ∫ Q, D.eigval n * D.eigfun n P * D.eigfun n Q * D.eigfun m Q ∂D.vol
        = if n = m then D.eigval m * D.eigfun m P else 0 := by
    intro n
    have h1 : (fun Q : ComplexRationalPoint C σ =>
        D.eigval n * D.eigfun n P * D.eigfun n Q * D.eigfun m Q)
        = (fun Q => (D.eigval n * D.eigfun n P) * (D.eigfun n Q * D.eigfun m Q)) := by
      funext Q; ring
    have hstep : ∫ Q, D.eigval n * D.eigfun n P * D.eigfun n Q * D.eigfun m Q ∂D.vol
        = (D.eigval n * D.eigfun n P) * ∫ Q, D.eigfun n Q * D.eigfun m Q ∂D.vol := by
      rw [h1]; exact integral_const_mul _ _
    rw [hstep, D.eigfun_orthonormal n m]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]
  simp_rw [hterm] at h
  have hdelta : HasSum (fun n : ℕ => if n = m then D.eigval m * D.eigfun m P else 0)
      (D.eigval m * D.eigfun m P) :=
    hasSum_ite_eq m _
  exact h.unique hdelta

/-- The spectral data assembles into the named Green data, discharging
    `M5ArakelovGreenData` up to the metric (which the data does not provide). -/
def toM5ArakelovGreenData (L : C.X.Modules)
    (metric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    M5ArakelovGreenData C σ hSmooth L where
  vol := D.vol
  volFinite := D.volFinite
  vol_mass_one := D.vol_mass_one
  green := D.green
  green_symm := fun P Q hPQ hQP => D.green_symm P Q hPQ hQP
  green_mean_zero := fun P => D.green_zero_mean P
  metric := metric

end ArakelovGreenSpectralData

/-- Existence of Arakelov Green spectral data for the actual Arakelov
    Laplacian.  This is THE analytic input of Stage 1B: the scalar Laplacian
    on the closed Riemann surface has compact resolvent with the stated
    spectral resolution (eigenvalues, continuous orthonormal eigenfunctions,
    kernel convergence).  The L² spectral pattern is proved available via
    the ported theory (`M5ResolventPort`); eigenfunction regularity and
    Mercer convergence for the closed surface are the remaining analysis. -/
def ArakelovGreenSpectralDataExists : Prop :=
  Nonempty (ArakelovGreenSpectralData C σ hSmooth)

/-- From the existence hypothesis, the named Green data is discharged
    (given the coefficient metric, which the repo constructs separately). -/
def m5ArakelovGreenData_of_spectral (L : C.X.Modules)
    (hExists : ArakelovGreenSpectralDataExists C σ hSmooth)
    (metric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    M5ArakelovGreenData C σ hSmooth L :=
  hExists.some.toM5ArakelovGreenData L metric

end ArithCoh.Archimedean
