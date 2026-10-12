module

public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectrum
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpectralSums
public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaHolomorphy

/-! Spectral zeta of the complete original degree-one eigenvalue family.

The imported full Hilbert basis consists of actual DD* eigenvectors with
both unbounded domains proved. Its positive eigenvalue indices are exactly
the original degree-zero positive indices. Reindexing proves absolute
Dirichlet summability and equality with the already constructed continuation.
Thus the degree-one eigenvalue-series determinant is the actual constructed
degree-zero determinant, without a supplied continuation or trace premise.

This does not identify a bounded heat semigroup with the functional calculus
of DD*, or assert equality of its operator domain with a diagonal domain.
Those operator statements and geometric norm-comparison theorems remain
separate from the spectral zeta of this complete actual eigenvalue family. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- Transport summability before specializing either index to a geometric
spectral family. This keeps the elaboration boundary independent of the
constructed spectral-control and continuation records. -/
private theorem fullOne_summable_of_equiv {ι κ : Type*} (e : ι ≃ κ)
    {f : ι → ℂ} {g : κ → ℂ} (hg : Summable g)
    (hfg : ∀ i, f i = g (e i)) : Summable f := by
  have h : Summable (fun i : ι => g (e i)) := e.summable_iff.mpr hg
  exact h.congr (fun i => (hfg i).symm)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFullOneSpectralZetaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "J" => {i : I // Sigma.fst i ≠ 1}
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedFullOneEigenvalue C σ hSmooth L P A H
local notation "P0" => HeatZetaBridge.PositiveIndex ev0
local notation "P1" => HeatZetaBridge.PositiveIndex ev1
local notation "zeta0" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A H

/-- Removing zero eigenvalues from the full actual basis removes precisely
its harmonic summand. -/
def complexFibreIntegratedFullOnePositiveIndexEquivNonfixed : P1 ≃ J where
  toFun k := match k with
    | ⟨Sum.inl i, _⟩ => i
    | ⟨Sum.inr _, h⟩ => False.elim (h rfl)
  invFun i := ⟨Sum.inl i,
    (complexFibreIntegratedNonfixedBasis_laplacian_pos C σ hSmooth L P A H i).ne'⟩
  left_inv := by
    rintro ⟨k, hk⟩
    cases k with
    | inl i => rfl
    | inr j => exact False.elim (hk rfl)
  right_inv := fun _ => rfl

/-- The full original degree-one positive multiplicity index is equivalent
to the actual positive index used in the constructed degree-zero zeta. -/
def complexFibreIntegratedFullOnePositiveIndexEquiv : P1 ≃ P0 :=
  (complexFibreIntegratedFullOnePositiveIndexEquivNonfixed C σ hSmooth L P A H).trans
    (complexFibreIntegratedPositiveOneIndexEquiv C σ hSmooth L P A H)

local notation "e" => complexFibreIntegratedFullOnePositiveIndexEquiv C σ hSmooth L P A H

theorem complexFibreIntegratedFullOnePositiveIndexEquiv_eigenvalue (i : P1) :
    ev1 i.val = ev0 (e i).val := by
  rcases i with ⟨i, hi⟩
  cases i with
  | inl j =>
      change ev0 j.val = ev0 j.val
      rfl
  | inr j => exact False.elim (hi rfl)

/-- Use the proved Mellin summability theorem directly, without projecting
and reducing the constructed zeta-continuation record. -/
private theorem complexFibreIntegratedFullOne_degreeZeroDirichlet_summable
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : P0 => (ev0 i.val : ℂ) ^ (-s)) :=
  HeatZetaBridge.SpectralControl.positive_complexPower_summable
    (eigenvalue := ev0) (complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H) hs

theorem complexFibreIntegratedFullOnePositiveDirichlet_summable
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : P1 => (ev1 i.val : ℂ) ^ (-s)) := by
  apply fullOne_summable_of_equiv e
    (g := fun i : P0 => (ev0 i.val : ℂ) ^ (-s))
  · exact complexFibreIntegratedFullOne_degreeZeroDirichlet_summable C σ hSmooth L P A H hs
  · intro i
    rw [complexFibreIntegratedFullOnePositiveIndexEquiv_eigenvalue C σ hSmooth L P A H i]

theorem complexFibreIntegratedFullOnePositiveDirichletSeries_eq (s : ℂ) :
    (∑' i : P1, (ev1 i.val : ℂ) ^ (-s)) =
      ∑' i : P0, (ev0 i.val : ℂ) ^ (-s) := by
  calc
    _ = ∑' i : P1, (ev0 (e i).val : ℂ) ^ (-s) := by
      apply tsum_congr
      intro i
      rw [complexFibreIntegratedFullOnePositiveIndexEquiv_eigenvalue]
    _ = _ := (e).tsum_eq (fun i : P0 => (ev0 i.val : ℂ) ^ (-s))

theorem complexFibreIntegratedFullOnePositiveHeatSeries_eq (t : ℝ) :
    (∑' i : P1, Real.exp (-t * ev1 i.val)) =
      ∑' i : P0, Real.exp (-t * ev0 i.val) := by
  calc
    _ = ∑' i : P1, Real.exp (-t * ev0 (e i).val) := by
      apply tsum_congr
      intro i
      rw [complexFibreIntegratedFullOnePositiveIndexEquiv_eigenvalue]
    _ = _ := (e).tsum_eq (fun i : P0 => Real.exp (-t * ev0 i.val))

/-- The proved continuation of the positive Dirichlet series of the full
original DD* eigenbasis. Its identification with that series is below. -/
def complexFibreIntegratedFullOneSpectralZeta : ℂ → ℂ := zeta0

local notation "zeta1" => complexFibreIntegratedFullOneSpectralZeta C σ hSmooth L P A H

theorem complexFibreIntegratedFullOneSpectralZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    zeta1 s = ∑' i : P1, (ev1 i.val : ℂ) ^ (-s) := by
  exact (complexFibreIntegratedSpectralZeta_eq_tsum C σ hSmooth L P A H hs).trans
    (complexFibreIntegratedFullOnePositiveDirichletSeries_eq C σ hSmooth L P A H s).symm

theorem complexFibreIntegratedFullOneSpectralZeta_eq_degreeZero : zeta1 = zeta0 := rfl

theorem complexFibreIntegratedFullOneSpectralZeta_analyticOnNhd :
    AnalyticOnNhd ℂ zeta1 ({s : ℂ | -(1 / (2 : ℝ)) < s.re} \ {1}) :=
  complexFibreIntegratedSpectralZeta_analyticOnNhd C σ hSmooth L P A H

theorem complexFibreIntegratedFullOneSpectralZeta_differentiable_zero :
    DifferentiableAt ℂ zeta1 0 :=
  complexFibreIntegratedSpectralZeta_differentiable_zero C σ hSmooth L P A H

theorem complexFibreIntegratedFullOneSpectralZeta_deriv_zero_im :
    (deriv zeta1 0).im = 0 :=
  complexFibreIntegratedSpectralZeta_deriv_zero_im C σ hSmooth L P A H

/-- The regularized determinant of the complete actual degree-one
eigenvalue family, with its genuine harmonic zero modes omitted. -/
def complexFibreIntegratedFullOneZetaDeterminant : ℝ := Real.exp (-(deriv zeta1 0).re)

theorem complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero :
    complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H =
      complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H := rfl

theorem complexFibreIntegratedFullOneZetaDeterminant_pos :
    0 < complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H :=
  Real.exp_pos _

theorem complexFibreIntegratedFullOneZetaDeterminant_log :
    Real.log (complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H) =
      -(deriv zeta1 0).re := Real.log_exp _

end ArithCoh.Archimedean
