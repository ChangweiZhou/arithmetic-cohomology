module

public import RequestProject.Jorgenson.ForwardDeligneBottChernExt
public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Deligne §5.11 / (10.1.1): the degree-two Bott–Chern class of an extension on a curve

For an extension `0 → V' → V → V'' → 0` of holomorphic bundles on a curve, with metric `g`
on `V` and induced/quotient metrics `g', g''`, Deligne (5.11) splits `V = V' ⊕ V''` by the
`C^∞` orthogonal splitting, writes `∂̄_V = [[∂̄', α], [0, ∂̄'']]` with second fundamental form
`α ∈ A^{0,1}(Hom(V'', V'))`, and for the deformed family `V_λ` finds the curvature block
`(K_λ)₂₂ = K'' − ‖λ‖ α*α`. The secondary class (5.11.3) is

  `δ = ∫₀¹ Tr{ e^{−K_t/2πi} pr'' − e^{−K''/2πi} } d log t`,

whose degree-two component is (10.1.1) `δ²(h) = (1/2πi) ∫₀¹ Tr(α*α) dt = (1/2πi) Tr(α*α)`.

## Chart model

On a chart `z` of the curve, in a *holomorphic* adapted frame (`e'` a holomorphic frame of
`V'`, the remaining vectors a holomorphic lift of a frame of `V''`), the metric is the
smooth Gram matrix `G(z) = [[A, B], [Bᴴ, D]]`; `g' = A`, `g'' = S = D − Bᴴ A⁻¹ B`
(`ForwardDeligneBottChernExt`: the Schur complement is the quotient metric, and
`y ↦ (−A⁻¹B y, y)` is the `g`-orthogonal lift). Applying `∂̄` to the orthogonal lift of a
holomorphic `y` gives `α = a dz̄` with

  `a = −∂̄(A⁻¹ B)`                                         (`secondFundamental`)

and the adjoint for `g', g''` is `α* = S⁻¹ aᴴ A dz`, so `α*α = X dz ∧ dz̄` with
`X = S⁻¹ aᴴ A a` (`alphaStarAlpha`). A `(1,1)` form is represented by its `dz∧dz̄`
coefficient; the degree-`(1,1)` part of `e^{−K/2πi}` is `−K/2πi`.

Proved:
* `delta2Coeff_eq` — (10.1.1): the transgression integral `∫₀¹ (−1/2πi) Tr((K_t)₂₂ − K'') dt/t`
  equals `(1/2πi) Tr X` (the integrand is constant: the logarithmic divergence of (5.11.1)
  cancels exactly in degree two).
* `delta2Density_eq` — with `[dz∧dz̄] = −2i`, the density of `δ²` against `dx dy` is
  `−(1/π) Tr(S⁻¹ aᴴ A a)`.
* `trace_alphaStarAlpha_nonneg` — `Tr(S⁻¹ aᴴ A a) ≥ 0` (real) for positive `A, S`; hence
  `delta2Density_nonpos` and `bottChernExponent_nonpos`: `δ²` is a real nonpositive `(1,1)`
  form and its integral `∫_X δ²` is `≤ 0` (the 10.2(ii) exponent is `−∫_X δ²`, see
  `ForwardDeligneIC2Metric` for the sign).
* `trace_alphaStarAlpha_unitary` — in unitary frames (`A = 1`, `S = 1`),
  `Tr(α*α) = Σ |aᵢₖ|²`.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder
open ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneBottChern

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The second fundamental form `α = a dz̄`, `a = −∂̄(A⁻¹B)`, in a holomorphic adapted frame:
`∂̄` of the `g`-orthogonal lift `y ↦ (−A⁻¹B y, y)` of a holomorphic section `y` of `V''`. -/
def secondFundamental (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (z : ℂ) :
    Matrix ι κ ℂ :=
  Matrix.of fun i k => -localDbar (fun w => ((A w)⁻¹ * B w) i k) z

/-- The `dz ∧ dz̄` coefficient of `α*α ∈ A^{1,1}(End V'')`: `α* = S⁻¹ aᴴ A dz`. -/
def alphaStarAlpha (A : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) (a : Matrix ι κ ℂ) :
    Matrix κ κ ℂ :=
  S⁻¹ * aᴴ * A * a

/-- The `(2,2)` block of the curvature of the deformed family `V_t`, `‖λ‖ = t` (Deligne 5.11):
`K'' − t α*α` (as `dz∧dz̄` coefficients). -/
def deformedCurvature22 (K'' X : Matrix κ κ ℂ) (t : ℝ) : Matrix κ κ ℂ := K'' - (t : ℂ) • X

/-- The `(1,1)` component of `Tr{e^{−K_t/2πi} pr'' − e^{−K''/2πi}}`. -/
def transgressionIntegrand (K'' X : Matrix κ κ ℂ) (t : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * trace (deformedCurvature22 K'' X t - K'')

/-- (5.11.3) in degree two: `δ² = ∫₀¹ (…) d log t` (as a `dz∧dz̄` coefficient). -/
def delta2Coeff (K'' X : Matrix κ κ ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, transgressionIntegrand K'' X t / t

/-- **(10.1.1).** `δ²(h) = (1/2πi) ∫₀¹ Tr(α*α) dt = (1/2πi) Tr(α*α)`; in particular it does
not depend on `K''`. -/
theorem delta2Coeff_eq (K'' X : Matrix κ κ ℂ) :
    delta2Coeff K'' X = 1 / (2 * (Real.pi : ℂ) * Complex.I) * trace X := by
  have h : ∀ t : ℝ, t ≠ 0 → transgressionIntegrand K'' X t / t =
      1 / (2 * (Real.pi : ℂ) * Complex.I) * trace X := by
    intro t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [transgressionIntegrand, deformedCurvature22, sub_sub_cancel_left, trace_neg,
      trace_smul, smul_eq_mul]
    field_simp
  unfold delta2Coeff
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 1 / (2 * (Real.pi : ℂ) * Complex.I) *
      trace X) ?_]
  · simp
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact h t ht.1.ne'

/-- The density of `δ²` against `dx dy`: `δ²·[dz∧dz̄] = −(1/π) Tr X`. -/
def delta2Density (X : Matrix κ κ ℂ) : ℂ :=
  delta2Coeff 0 X * orientedCoefficient (wedgeOne dz dbarz)

theorem delta2Density_eq (X : Matrix κ κ ℂ) :
    delta2Density X = -(1 / (Real.pi : ℂ)) * trace X := by
  rw [delta2Density, delta2Coeff_eq, dz_wedge_dbarz_orientation]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

set_option linter.deprecated false in
/-- `Tr(α*α) = Tr(S⁻¹ aᴴ A a) ≥ 0` for positive definite `A` (on `V'`) and `S` (on `V''`). -/
theorem trace_alphaStarAlpha_nonneg {A : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} (hA : A.PosDef)
    (hS : S.PosDef) (a : Matrix ι κ ℂ) : 0 ≤ trace (alphaStarAlpha A S a) := by
  obtain ⟨R, -, hR⟩ := posDef_iff_eq_conjTranspose_mul_self.mp hS.inv
  have hQ : (aᴴ * A * a).PosSemidef := hA.posSemidef.conjTranspose_mul_mul_same a
  have e : trace (alphaStarAlpha A S a) = trace (R * (aᴴ * A * a) * Rᴴ) := by
    rw [alphaStarAlpha, hR, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      trace_mul_comm Rᴴ]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (hQ.mul_mul_conjTranspose_same R).trace_nonneg

/-- `δ²` is a real nonpositive density. -/
theorem delta2Density_nonpos {A : Matrix ι ι ℂ} {S : Matrix κ κ ℂ} (hA : A.PosDef)
    (hS : S.PosDef) (a : Matrix ι κ ℂ) : delta2Density (alphaStarAlpha A S a) ≤ 0 := by
  rw [delta2Density_eq]
  have h := trace_alphaStarAlpha_nonneg hA hS a
  have hpi : (0 : ℂ) ≤ 1 / (Real.pi : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (by positivity)
  have := mul_nonneg hpi h
  rw [neg_mul]
  exact neg_nonpos.mpr this

/-- In unitary frames `Tr(α*α) = Σ |aᵢₖ|²`. -/
theorem trace_alphaStarAlpha_unitary (a : Matrix ι κ ℂ) :
    trace (alphaStarAlpha (1 : Matrix ι ι ℂ) (1 : Matrix κ κ ℂ) a) =
      ∑ i, ∑ k, (Complex.normSq (a i k) : ℂ) := by
  rw [alphaStarAlpha, inv_one, Matrix.one_mul, Matrix.mul_one, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- The Bott–Chern integral `∫_X δ²` (10.2(ii) uses its negative) over a chart, for a chart metric
family (`A, B, D` smooth in `z`), against a measure `μ` (e.g. `w · dx dy` with a partition
weight `w ≥ 0` absorbed in `μ`). -/
def bottChernExponent (μ : Measure ℂ) (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ)
    (D : ℂ → Matrix κ κ ℂ) : ℝ :=
  ∫ z, (delta2Density (alphaStarAlpha (A z) (quotientMetric (A z) (B z) (D z))
    (secondFundamental A B z))).re ∂μ

/-- **The exponent is nonpositive** for any positive-definite family of metrics. -/
theorem bottChernExponent_nonpos (μ : Measure ℂ) {A : ℂ → Matrix ι ι ℂ}
    {B : ℂ → Matrix ι κ ℂ} {D : ℂ → Matrix κ κ ℂ}
    (hG : ∀ z, (fromBlocks (A z) (B z) (B z)ᴴ (D z)).PosDef) :
    bottChernExponent μ A B D ≤ 0 := by
  refine integral_nonpos fun z => ?_
  have h := delta2Density_nonpos (posDef_induced (hG z)) (posDef_quotient (hG z))
    (secondFundamental A B z)
  exact (Complex.nonpos_iff.mp h).1
  
end ArithCoh.Jorgenson.DeligneBottChern
