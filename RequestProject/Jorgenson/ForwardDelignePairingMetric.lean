module

public import RequestProject.Archimedean.ChartForms
public import RequestProject.Archimedean.ChartStokes
public import RequestProject.Archimedean.ChartDbarAdjoint

/-!
# Deligne §1.4–1.5: the metric (1.5.1) on the Deligne pairing, chart-level model

Deligne defines, for metrized line bundles `L, M` and meromorphic sections `ℓ, m` with
disjoint divisors (`‖·‖` = squared length),

  `log‖⟨ℓ,m⟩‖ = ∫_X (1/2πi) d'd'' log‖ℓ‖ · log‖m‖ + log‖ℓ‖[div m] + log‖m‖[div ℓ]`   (1.5.1)

(`d'd''` in the sense of distributions), and must check it is compatible with (1.4.1):
`⟨fℓ,m⟩ = f(div m)⟨ℓ,m⟩`, `⟨ℓ,fm⟩ = f(div ℓ)⟨ℓ,m⟩` — the metric form of Weil reciprocity.

## What is modeled

The branch has no global theory of meromorphic sections on X_σ. We work on **P¹ in its
affine chart ℂ**, with metrized line bundles whose metric is flat (constant) outside a
compact subset of ℂ and sections whose divisors avoid `∞`. In the chart, the log-norm of
such a section is (`ChartLogNorm`)

  `u(z) = κ + φ(z) + Σₐ nₐ · log|z − a|²`,

with `κ` a constant, `φ` a compactly supported smooth test function on a chart open set
`Ω` (`𝓓(Ω, ℂ)`, the branch's test space), and `div = Σ nₐ a` of degree `0` (so `u` is smooth,
in fact constant, near `∞`). A rational function `f = c ∏ (z − a)^{eₐ}` with `Σ eₐ = 0`
(regular and invertible at `∞`) has log-norm `log|f|² = 2 log|c| + Σ eₐ log|z−a|²`
(`rationalLogNorm`, `rationalLogNorm_eval_eq`), and `ℓ ↦ fℓ` is `u ↦ u + log|f|²`.

**Single analytic input.** `LogPointCharge Ω`: `log|z − a|` is integrable against tests and
`∫ log|z−a| Δψ = 2π ψ(a)` (the weak Laplacian of `log|z|` is `2π δ₀`). This is proved on `main`
(`logDist_test_integrable`, `logDistTestPairing_laplacian` in
`RequestProject/Archimedean/ChartLogNorm*.lean`), which are *not* on this branch; the
discharge is `ForwardDelignePairingPointCharge.lean`, which needs those files. Here it is a
named hypothesis of the theorems that use it.

The distribution `(1/2πi) d'd'' u` is `−(1/4π) Δφ dx dy − Σ nₐ δₐ`:
* `deligne_ddc_constant`: `(1/2πi) d'd'' = (1/2πi)·(1/4)Δ·[dz∧dz̄] = −(1/4π) Δ dx dy` on smooth
  functions (oriented coefficient `[dz∧dz̄] = −2i`);
* `poincareLelong_chart`: `(1/2πi) d'd'' log|z−a|² = −δₐ`, i.e. for every test `ψ`,
  `−(1/4π) ∫ log|z−a|² Δψ = −ψ(a)` (from `LogPointCharge`);
* `integral_chartLaplacian`: `∫ Δφ = 0`, so constants carry no charge.

Accordingly the distributional integral in (1.5.1) is *defined* as (`ddcPairing`)
`⟨(1/2πi)d'd''u, v⟩ := −(1/4π) ∫ Δφᵤ · v − Σₐ nₐ v(a)` (an honest Lebesgue integral: `Δφᵤ`
is a test function, `v` locally integrable), and (1.5.1) is `delignePairingLog`.

## Proved

* `delignePairingLog_eq`: closed form
  `log‖⟨ℓ,m⟩‖ = −(1/4π) ∫ Δφᵤ · φᵥ + Σₐ Σ_b nₐ m_b log|a − b|²`.
* `delignePairingLog_add_left` / `_add_right`: bi-additivity in the log-norm data.
* `delignePairingLog_rational_left`: `log‖⟨fℓ, m⟩‖ = log‖⟨ℓ,m⟩‖ + log|f|²(div m)`, and
  `delignePairingLog_rational_right`: `log‖⟨ℓ, gm⟩‖ = log‖⟨ℓ,m⟩‖ + log|g|²(div ℓ)` — (1.4.1)
  for squared lengths, i.e. independence of the choice of `(ℓ, m)` modulo (1.4.1).
* `rational_divisor_eval_eq`: with disjoint divisors, `log|f|²(div m)` is
  `Σ_b m_b log|f(b)|²` for the actual rational function `f`.
* `weil_reciprocity_abs`: for rational functions on P¹ regular and invertible at `∞`, with
  disjoint divisors, `|f(div g)| = |g(div f)|` (as `Σ_b e'_b log|f b| = Σ_a e_a log|g a|`).
* `delignePairingLog_symm`: `log‖⟨ℓ,m⟩‖ = log‖⟨m,ℓ⟩‖` (Green's identity for tests).
-/

@[expose] public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped Distributions ContDiff
open ArithCoh.Archimedean

namespace ArithCoh.Jorgenson.DeligneSerre

/-! ### Normalizations -/

/-- `(1/2πi) d'd''` on smooth functions: `d'd''u = (∂∂̄u) dz∧dz̄ = (Δu/4) dz∧dz̄`, and
`(1/2πi)·(1/4)·[dz∧dz̄] = −1/(4π)`. -/
theorem deligne_ddc_constant :
    (1 / (2 * (Real.pi : ℂ) * I)) * ((1 / 4) * orientedCoefficient (wedgeOne dz dbarz)) =
      -(1 / (4 * (Real.pi : ℂ))) := by
  rw [dz_wedge_dbarz_orientation]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

variable {Ω : Opens ℂ}

/-- `log|z − a|` as a complex-valued function. -/
def logDist (a z : ℂ) : ℂ := (Real.log ‖z - a‖ : ℂ)

/-- The weak Laplacian of `log|z − a|` is `2π δₐ` (with local integrability against tests). -/
structure LogPointCharge (Ω : Opens ℂ) : Prop where
  integrable : ∀ (a : ℂ) (ψ : 𝓓(Ω, ℂ)), Integrable (fun z => logDist a z * ψ z)
  charge : ∀ (a : ℂ) (ψ : 𝓓(Ω, ℂ)),
    (∫ z, logDist a z * chartLaplacian Ω ψ z) = (2 * (Real.pi : ℂ)) * ψ a

/-- A directional derivative of a test function integrates to zero. -/
theorem integral_fderiv_test (g : 𝓓(Ω, ℂ)) (v : ℂ) : (∫ z, fderiv ℝ g z v) = 0 := by
  have hg : Differentiable ℝ (g : ℂ → ℂ) := g.contDiff.differentiable (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℂ)) (g := (g : ℂ → ℂ)) (v := v)
    (by simp) (by
      simp only [one_mul]
      exact Continuous.integrable_of_hasCompactSupport
        ((contDiff_infty_iff_fderiv.mp g.contDiff).2.continuous.clm_apply continuous_const)
        (g.hasCompactSupport.fderiv_apply ℝ v))
    (by
      simp only [one_mul]
      exact g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
    (differentiable_const _) hg
  simpa using h

/-- Constants carry no charge: `∫ Δφ = 0`. -/
theorem integral_chartLaplacian (φ : 𝓓(Ω, ℂ)) : (∫ z, chartLaplacian Ω φ z) = 0 := by
  have h1 := integral_fderiv_test (chartDirectional Ω 1 φ) 1
  have h2 := integral_fderiv_test (chartDirectional Ω I φ) I
  have hfun : (fun z => chartLaplacian Ω φ z) =
      fun z => fderiv ℝ (chartDirectional Ω 1 φ) z 1 +
        fderiv ℝ (chartDirectional Ω I φ) z I := by
    funext z; rfl
  rw [hfun, integral_add, h1, h2, add_zero]
  · exact Continuous.integrable_of_hasCompactSupport
      ((contDiff_infty_iff_fderiv.mp (chartDirectional Ω 1 φ).contDiff).2.continuous.clm_apply
        continuous_const) ((chartDirectional Ω 1 φ).hasCompactSupport.fderiv_apply ℝ 1)
  · exact Continuous.integrable_of_hasCompactSupport
      ((contDiff_infty_iff_fderiv.mp (chartDirectional Ω I φ).contDiff).2.continuous.clm_apply
        continuous_const) ((chartDirectional Ω I φ).hasCompactSupport.fderiv_apply ℝ I)

/-- **Poincaré–Lelong in a chart.** `(1/2πi) d'd'' log|z − a|² = −δₐ`: for every test `ψ`,
`−(1/4π) ∫ log|z−a|² Δψ = −ψ(a)`. -/
theorem poincareLelong_chart (hPL : LogPointCharge Ω) (a : ℂ) (ψ : 𝓓(Ω, ℂ)) :
    -(1 / (4 * (Real.pi : ℂ))) * (∫ z, (2 * logDist a z) * chartLaplacian Ω ψ z) =
      -ψ a := by
  have h := hPL.charge a ψ
  have hfun : (fun z => (2 * logDist a z) * chartLaplacian Ω ψ z) =
      fun z => 2 * (logDist a z * chartLaplacian Ω ψ z) := by
    funext z; ring
  rw [hfun, integral_const_mul, h]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-! ### Chart log-norm data -/

/-- Log-norm data `u = κ + φ + Σ nₐ log|z−a|²` of a metrized section on P¹ (affine chart),
metric flat outside a compact set, divisor of degree zero avoiding `∞`. -/
structure ChartLogNorm (Ω : Opens ℂ) where
  κ : ℂ
  φ : 𝓓(Ω, ℂ)
  div : ℂ →₀ ℤ
  deg_zero : div.sum (fun _ n => (n : ℂ)) = 0

namespace ChartLogNorm

/-- The log-norm function `log‖ℓ‖(z)`. -/
def eval (u : ChartLogNorm Ω) (z : ℂ) : ℂ :=
  u.κ + u.φ z + u.div.sum (fun a n => (n : ℂ) * (2 * logDist a z))

/-- Evaluation `F[D] = Σ n_b F(b)` of a function on a divisor. -/
def onDivisor (D : ℂ →₀ ℤ) (F : ℂ → ℂ) : ℂ := D.sum (fun b n => (n : ℂ) * F b)

/-- Tensor product of metrized sections: log-norms add. -/
instance : Add (ChartLogNorm Ω) where
  add u v :=
    { κ := u.κ + v.κ
      φ := u.φ + v.φ
      div := u.div + v.div
      deg_zero := by
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
          u.deg_zero, v.deg_zero, add_zero] }

@[simp] theorem add_κ (u v : ChartLogNorm Ω) : (u + v).κ = u.κ + v.κ := rfl
@[simp] theorem add_φ (u v : ChartLogNorm Ω) : (u + v).φ = u.φ + v.φ := rfl
@[simp] theorem add_div (u v : ChartLogNorm Ω) : (u + v).div = u.div + v.div := rfl

theorem eval_add (u v : ChartLogNorm Ω) (z : ℂ) : (u + v).eval z = u.eval z + v.eval z := by
  simp only [eval, add_κ, add_φ, add_div]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  change _ + (u.φ z + v.φ z) + _ = _
  ring

theorem onDivisor_add_left (D D' : ℂ →₀ ℤ) (F : ℂ → ℂ) :
    onDivisor (D + D') F = onDivisor D F + onDivisor D' F :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem onDivisor_add_right (D : ℂ →₀ ℤ) (F G : ℂ → ℂ) :
    onDivisor D (fun z => F z + G z) = onDivisor D F + onDivisor D G := by
  simp only [onDivisor, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem onDivisor_const (u : ChartLogNorm Ω) (c : ℂ) : onDivisor u.div (fun _ => c) = 0 := by
  have h := u.deg_zero
  simp only [onDivisor, Finsupp.sum] at h ⊢
  rw [← Finset.sum_mul, h, zero_mul]

/-- The distributional integral `⟨(1/2πi) d'd'' u, v⟩` with
`(1/2πi)d'd''u = −(1/4π)Δφᵤ dx dy − Σ nₐ δₐ`. -/
def ddcPairing (u v : ChartLogNorm Ω) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ))) * (∫ z, chartLaplacian Ω u.φ z * v.eval z) -
    onDivisor u.div v.eval

/-- Deligne's (1.5.1): `log‖⟨ℓ,m⟩‖`. -/
def delignePairingLog (u v : ChartLogNorm Ω) : ℂ :=
  ddcPairing u v + onDivisor v.div u.eval + onDivisor u.div v.eval

/-- The bilinear "divisor–divisor" term `Σₐ Σ_b nₐ m_b log|a−b|²`. -/
def divisorLogPairing (D E : ℂ →₀ ℤ) : ℂ :=
  onDivisor D (fun a => onDivisor E (fun b => 2 * logDist b a))

theorem eval_eq_onDivisor (u : ChartLogNorm Ω) (z : ℂ) :
    u.eval z = u.κ + u.φ z + onDivisor u.div (fun a => 2 * logDist a z) := rfl

/-- Expansion of `∫ Δφ · v`. -/
theorem integral_laplacian_mul_eval (hPL : LogPointCharge Ω) (φ : 𝓓(Ω, ℂ))
    (v : ChartLogNorm Ω) :
    (∫ z, chartLaplacian Ω φ z * v.eval z) =
      (∫ z, chartLaplacian Ω φ z * v.φ z) +
        onDivisor v.div (fun b => 4 * (Real.pi : ℂ) * φ b) := by
  have hΔ : Continuous (chartLaplacian Ω φ : ℂ → ℂ) := (chartLaplacian Ω φ).contDiff.continuous
  have hΔc := (chartLaplacian Ω φ).hasCompactSupport
  have i0 : Integrable (fun z => chartLaplacian Ω φ z * v.κ) :=
    (hΔ.mul continuous_const).integrable_of_hasCompactSupport hΔc.mul_right
  have i1 : Integrable (fun z => chartLaplacian Ω φ z * v.φ z) :=
    (hΔ.mul v.φ.contDiff.continuous).integrable_of_hasCompactSupport hΔc.mul_right
  have ilog : ∀ b, Integrable (fun z => logDist b z * chartLaplacian Ω φ z) :=
    fun b => hPL.integrable b (chartLaplacian Ω φ)
  have hfun : (fun z => chartLaplacian Ω φ z * v.eval z) =
      fun z => (chartLaplacian Ω φ z * v.κ + chartLaplacian Ω φ z * v.φ z) +
        ∑ b ∈ v.div.support, ((v.div b : ℂ) * 2) *
          (logDist b z * chartLaplacian Ω φ z) := by
    funext z
    simp only [eval, Finsupp.sum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  have i01 : Integrable (fun z => chartLaplacian Ω φ z * v.κ + chartLaplacian Ω φ z * v.φ z) :=
    i0.add i1
  have isum : Integrable (fun z => ∑ b ∈ v.div.support, ((v.div b : ℂ) * 2) *
      (logDist b z * chartLaplacian Ω φ z)) :=
    integrable_finset_sum _ fun b _ => (ilog b).const_mul _
  rw [hfun, integral_add i01 isum, integral_add i0 i1,
    integral_finset_sum _ fun b _ => (ilog b).const_mul _,
    integral_mul_const, integral_chartLaplacian, zero_mul, zero_add]
  congr 1
  simp only [onDivisor, Finsupp.sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  rw [hPL.charge b φ]
  ring

/-- **Closed form of (1.5.1).**
`log‖⟨ℓ,m⟩‖ = −(1/4π) ∫ Δφᵤ φᵥ + Σₐ Σ_b nₐ m_b log|a−b|²`. -/
theorem delignePairingLog_eq (hPL : LogPointCharge Ω) (u v : ChartLogNorm Ω) :
    delignePairingLog u v =
      -(1 / (4 * (Real.pi : ℂ))) * (∫ z, chartLaplacian Ω u.φ z * v.φ z) +
        divisorLogPairing v.div u.div := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold delignePairingLog ddcPairing
  rw [integral_laplacian_mul_eval hPL]
  have hu : onDivisor v.div u.eval =
      onDivisor v.div (fun _ => u.κ) + onDivisor v.div (fun b => u.φ b) +
        divisorLogPairing v.div u.div := by
    have he : u.eval = fun b => u.κ + u.φ b + onDivisor u.div (fun a => 2 * logDist a b) := rfl
    rw [he, onDivisor_add_right, onDivisor_add_right]
    rfl
  rw [hu, onDivisor_const]
  have hs : onDivisor v.div (fun b => 4 * (Real.pi : ℂ) * u.φ b) =
      4 * (Real.pi : ℂ) * onDivisor v.div (fun b => u.φ b) := by
    simp only [onDivisor, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hs]
  field_simp
  ring

/-! ### Bi-additivity and the change of sections (1.4.1) -/

theorem divisorLogPairing_add_left (D D' E : ℂ →₀ ℤ) :
    divisorLogPairing (D + D') E = divisorLogPairing D E + divisorLogPairing D' E :=
  onDivisor_add_left _ _ _

theorem divisorLogPairing_add_right (D E E' : ℂ →₀ ℤ) :
    divisorLogPairing D (E + E') = divisorLogPairing D E + divisorLogPairing D E' := by
  unfold divisorLogPairing
  simp only [onDivisor_add_left]
  exact onDivisor_add_right _ _ _

theorem delignePairingLog_add_left (hPL : LogPointCharge Ω) (u u' v : ChartLogNorm Ω) :
    delignePairingLog (u + u') v = delignePairingLog u v + delignePairingLog u' v := by
  rw [delignePairingLog_eq hPL, delignePairingLog_eq hPL, delignePairingLog_eq hPL, add_φ, add_div,
    divisorLogPairing_add_right, map_add]
  have i1 : Integrable (fun z => chartLaplacian Ω u.φ z * v.φ z) :=
    ((chartLaplacian Ω u.φ).contDiff.continuous.mul v.φ.contDiff.continuous
      ).integrable_of_hasCompactSupport (chartLaplacian Ω u.φ).hasCompactSupport.mul_right
  have i2 : Integrable (fun z => chartLaplacian Ω u'.φ z * v.φ z) :=
    ((chartLaplacian Ω u'.φ).contDiff.continuous.mul v.φ.contDiff.continuous
      ).integrable_of_hasCompactSupport (chartLaplacian Ω u'.φ).hasCompactSupport.mul_right
  have hfun : (fun z => (chartLaplacian Ω u.φ + chartLaplacian Ω u'.φ) z * v.φ z) =
      fun z => chartLaplacian Ω u.φ z * v.φ z + chartLaplacian Ω u'.φ z * v.φ z := by
    funext z
    change (chartLaplacian Ω u.φ z + chartLaplacian Ω u'.φ z) * v.φ z = _
    ring
  rw [hfun, integral_add i1 i2]
  ring

theorem delignePairingLog_add_right (hPL : LogPointCharge Ω) (u v v' : ChartLogNorm Ω) :
    delignePairingLog u (v + v') = delignePairingLog u v + delignePairingLog u v' := by
  rw [delignePairingLog_eq hPL, delignePairingLog_eq hPL, delignePairingLog_eq hPL, add_φ, add_div,
    divisorLogPairing_add_left]
  have i1 : Integrable (fun z => chartLaplacian Ω u.φ z * v.φ z) :=
    ((chartLaplacian Ω u.φ).contDiff.continuous.mul v.φ.contDiff.continuous
      ).integrable_of_hasCompactSupport (chartLaplacian Ω u.φ).hasCompactSupport.mul_right
  have i2 : Integrable (fun z => chartLaplacian Ω u.φ z * v'.φ z) :=
    ((chartLaplacian Ω u.φ).contDiff.continuous.mul v'.φ.contDiff.continuous
      ).integrable_of_hasCompactSupport (chartLaplacian Ω u.φ).hasCompactSupport.mul_right
  have hfun : (fun z => chartLaplacian Ω u.φ z * (v.φ + v'.φ) z) =
      fun z => chartLaplacian Ω u.φ z * v.φ z + chartLaplacian Ω u.φ z * v'.φ z := by
    funext z
    change chartLaplacian Ω u.φ z * (v.φ z + v'.φ z) = _
    ring
  rw [hfun, integral_add i1 i2]
  ring

theorem divisorLogPairing_symm (D E : ℂ →₀ ℤ) :
    divisorLogPairing D E = divisorLogPairing E D := by
  simp only [divisorLogPairing, onDivisor, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [logDist]
  rw [← norm_neg (a - b), neg_sub]
  ring

/-- Log-norm of a rational function `f = c ∏ (z − a)^{eₐ}`, `Σ eₐ = 0`, for the trivial
metric: `log|f|² = 2 log|c| + Σ eₐ log|z − a|²`. -/
def rationalLogNorm (c : ℂ) (E : ℂ →₀ ℤ) (hE : E.sum (fun _ n => (n : ℂ)) = 0) :
    ChartLogNorm Ω where
  κ := 2 * (Real.log ‖c‖ : ℂ)
  φ := 0
  div := E
  deg_zero := hE

/-- `log‖⟨ℓ,m⟩‖` of a pair of rational functions is the divisor–divisor term. -/
theorem delignePairingLog_rational (hPL : LogPointCharge Ω) (c c' : ℂ) (E E' : ℂ →₀ ℤ)
    (hE hE') :
    delignePairingLog (rationalLogNorm (Ω := Ω) c E hE) (rationalLogNorm c' E' hE') =
      divisorLogPairing E' E := by
  rw [delignePairingLog_eq hPL]
  simp [rationalLogNorm]

/-- `log|f|²` evaluated on a divisor: the constant drops out (degree zero). -/
theorem rationalLogNorm_onDivisor (u : ChartLogNorm Ω) (c : ℂ) (E : ℂ →₀ ℤ) (hE) :
    onDivisor u.div (rationalLogNorm (Ω := Ω) c E hE).eval = divisorLogPairing u.div E := by
  have h : (rationalLogNorm (Ω := Ω) c E hE).eval =
      fun a => 2 * (Real.log ‖c‖ : ℂ) + onDivisor E (fun b => 2 * logDist b a) := by
    funext a
    simp [eval_eq_onDivisor, rationalLogNorm]
  rw [h, onDivisor_add_right, onDivisor_const, zero_add]
  rfl

/-- **(1.4.1), first variable.** `log‖⟨fℓ, m⟩‖ = log‖⟨ℓ, m⟩‖ + log|f|²[div m]`. -/
theorem delignePairingLog_rational_left (hPL : LogPointCharge Ω) (u v : ChartLogNorm Ω)
    (c : ℂ) (E : ℂ →₀ ℤ) (hE) :
    delignePairingLog (rationalLogNorm c E hE + u) v =
      delignePairingLog u v + onDivisor v.div (rationalLogNorm (Ω := Ω) c E hE).eval := by
  rw [delignePairingLog_add_left hPL, rationalLogNorm_onDivisor, delignePairingLog_eq hPL]
  simp [rationalLogNorm]
  ring

/-- **(1.4.1), second variable.** `log‖⟨ℓ, gm⟩‖ = log‖⟨ℓ, m⟩‖ + log|g|²[div ℓ]`. -/
theorem delignePairingLog_rational_right (hPL : LogPointCharge Ω) (u v : ChartLogNorm Ω)
    (c : ℂ) (E : ℂ →₀ ℤ) (hE) :
    delignePairingLog u (rationalLogNorm c E hE + v) =
      delignePairingLog u v + onDivisor u.div (rationalLogNorm (Ω := Ω) c E hE).eval := by
  rw [delignePairingLog_add_right hPL, rationalLogNorm_onDivisor, delignePairingLog_eq hPL]
  simp [rationalLogNorm]
  rw [divisorLogPairing_symm E u.div]
  ring

/-! ### Connection with the actual rational function, Weil reciprocity -/

/-- The actual rational function `f(z) = c ∏ₐ (z − a)^{eₐ}`. -/
def rationalFun (c : ℂ) (E : ℂ →₀ ℤ) (z : ℂ) : ℂ := c * E.prod (fun a n => (z - a) ^ n)

/-- Off its divisor, `log|f(z)|² = 2 log|c| + Σ eₐ log|z − a|²`. -/
theorem rationalLogNorm_eval_eq (c : ℂ) (hc : c ≠ 0) (E : ℂ →₀ ℤ) (hE) {z : ℂ}
    (hz : z ∉ E.support) :
    (rationalLogNorm (Ω := Ω) c E hE).eval z = 2 * (Real.log ‖rationalFun c E z‖ : ℂ) := by
  have hne : ∀ a ∈ E.support, z - a ≠ 0 := fun a ha h =>
    hz (by rw [sub_eq_zero.mp h]; exact ha)
  have hprod : ‖E.prod (fun a n => (z - a) ^ n)‖ = ∏ a ∈ E.support, ‖z - a‖ ^ (E a) := by
    simp only [Finsupp.prod, norm_prod, norm_zpow]
  have hlog : Real.log ‖E.prod (fun a n => (z - a) ^ n)‖ =
      ∑ a ∈ E.support, (E a : ℝ) * Real.log ‖z - a‖ := by
    rw [hprod, Real.log_prod]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.log_zpow]
    · intro a ha
      exact zpow_ne_zero _ (norm_ne_zero_iff.mpr (hne a ha))
  have hp : E.prod (fun a n => (z - a) ^ n) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun a ha => zpow_ne_zero _ (hne a ha)
  rw [rationalFun, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hp),
    hlog]
  simp only [eval, rationalLogNorm, Finsupp.sum, logDist]
  push_cast
  have h0 : (0 : 𝓓(Ω, ℂ)) z = 0 := rfl
  rw [h0, add_zero, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

/-- With disjoint divisors, `log|f|²[div m] = Σ_b m_b log|f(b)|²`, the logarithm of
`|f(div m)|²` in Deligne's notation `f(Σ n_P P) = ∏ f(P)^{n_P}`. -/
theorem rational_divisor_eval_eq (D : ℂ →₀ ℤ) (c : ℂ) (hc : c ≠ 0) (E : ℂ →₀ ℤ) (hE)
    (hdisj : Disjoint D.support E.support) :
    onDivisor D (rationalLogNorm (Ω := Ω) c E hE).eval =
      onDivisor D (fun b => 2 * (Real.log ‖rationalFun c E b‖ : ℂ)) := by
  simp only [onDivisor, Finsupp.sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [rationalLogNorm_eval_eq c hc E hE (Finset.disjoint_left.mp hdisj hb)]

/-- **Weil reciprocity (P¹, functions regular and invertible at `∞`), metric form:**
`log|f(div g)|² = log|g(div f)|²` for disjoint divisors. -/
theorem weil_reciprocity_abs (c c' : ℂ) (hc : c ≠ 0) (hc' : c' ≠ 0) (E E' : ℂ →₀ ℤ)
    (hE : E.sum (fun _ n => (n : ℂ)) = 0) (hE' : E'.sum (fun _ n => (n : ℂ)) = 0)
    (hdisj : Disjoint E.support E'.support) :
    onDivisor E' (fun b => 2 * (Real.log ‖rationalFun c E b‖ : ℂ)) =
      onDivisor E (fun a => 2 * (Real.log ‖rationalFun c' E' a‖ : ℂ)) := by
  rw [← rational_divisor_eval_eq (Ω := ⊤) E' c hc E hE hdisj.symm,
    ← rational_divisor_eval_eq (Ω := ⊤) E c' hc' E' hE' hdisj]
  have h1 : onDivisor E' (rationalLogNorm (Ω := ⊤) c E hE).eval = divisorLogPairing E' E :=
    rationalLogNorm_onDivisor (rationalLogNorm (Ω := ⊤) c' E' hE') c E hE
  have h2 : onDivisor E (rationalLogNorm (Ω := ⊤) c' E' hE').eval = divisorLogPairing E E' :=
    rationalLogNorm_onDivisor (rationalLogNorm (Ω := ⊤) c E hE) c' E' hE'
  rw [h1, h2, divisorLogPairing_symm]

/-! ### Symmetry `⟨L,M⟩ ≅ ⟨M,L⟩` -/

/-- Green's identity for tests: `∫ Δφ ψ = ∫ φ Δψ`. -/
theorem integral_chartLaplacian_mul_symm (φ ψ : 𝓓(Ω, ℂ)) :
    (∫ z, chartLaplacian Ω φ z * ψ z) = ∫ z, φ z * chartLaplacian Ω ψ z := by
  have step : ∀ (f g : 𝓓(Ω, ℂ)) (w : ℂ),
      (∫ z, fderiv ℝ (chartDirectional Ω w f) z w * g z) =
        ∫ z, f z * fderiv ℝ (chartDirectional Ω w g) z w := by
    intro f g w
    have h1 := test_directional_integration_by_parts g (chartDirectional Ω w f) w
    have h2 := test_directional_integration_by_parts f (chartDirectional Ω w g) w
    have e1 : (∫ z, fderiv ℝ (chartDirectional Ω w f) z w * g z) =
        ∫ z, g z * fderiv ℝ (chartDirectional Ω w f) z w := by
      congr 1; funext z; ring
    have e2 : (∫ z, fderiv ℝ g z w * chartDirectional Ω w f z) =
        ∫ z, fderiv ℝ f z w * chartDirectional Ω w g z := by
      congr 1; funext z
      simp only [chartDirectional_apply]; ring
    rw [e1, h1, h2, e2]
  have hφ : (fun z => chartLaplacian Ω φ z * ψ z) =
      fun z => fderiv ℝ (chartDirectional Ω 1 φ) z 1 * ψ z +
        fderiv ℝ (chartDirectional Ω I φ) z I * ψ z := by
    funext z
    have e : chartLaplacian Ω φ z = fderiv ℝ (chartDirectional Ω 1 φ) z 1 +
        fderiv ℝ (chartDirectional Ω I φ) z I := rfl
    rw [e]; ring
  have hψ : (fun z => φ z * chartLaplacian Ω ψ z) =
      fun z => φ z * fderiv ℝ (chartDirectional Ω 1 ψ) z 1 +
        φ z * fderiv ℝ (chartDirectional Ω I ψ) z I := by
    funext z
    have e : chartLaplacian Ω ψ z = fderiv ℝ (chartDirectional Ω 1 ψ) z 1 +
        fderiv ℝ (chartDirectional Ω I ψ) z I := rfl
    rw [e]; ring
  rw [hφ, hψ, integral_add (integrable_test_fderiv_mul _ ψ 1)
      (integrable_test_fderiv_mul _ ψ I),
    integral_add (integrable_test_mul_fderiv φ _ 1) (integrable_test_mul_fderiv φ _ I),
    step φ ψ 1, step φ ψ I]

/-- **Symmetry of (1.5.1).** `log‖⟨ℓ,m⟩‖ = log‖⟨m,ℓ⟩‖`. -/
theorem delignePairingLog_symm (hPL : LogPointCharge Ω) (u v : ChartLogNorm Ω) :
    delignePairingLog u v = delignePairingLog v u := by
  rw [delignePairingLog_eq hPL, delignePairingLog_eq hPL, integral_chartLaplacian_mul_symm,
    divisorLogPairing_symm]
  congr 2
  congr 1; funext z; ring

end ChartLogNorm

end ArithCoh.Jorgenson.DeligneSerre
