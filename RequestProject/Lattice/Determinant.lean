module

public import Mathlib

/-!
# Determinant calibrations, Quillen metrics and the Deligne-pairing anomaly
(R.01, R.02, R.03, P.04)

* **R.01**: the finite determinant degree of `𝓞/𝔭^m` is `m · log N(𝔭)`; with the degree-one
  convention it is `-m · log N(𝔭)`.
* **R.02**: rescaling every archimedean norm by `T_σ⁻¹` adds `∑ log T_σ` to the arithmetic degree;
  together with the theta Euler formula this gives the Quillen Euler realization.
* **R.03**: the metric anomaly of the Deligne pairing, derived from the one-variable variation
  formula, the curvature change `c₁(L(u)) = c₁(L) + dd^c u` and the symmetry of `∫ u dd^c v`.
* **P.04**: horizontal theta slopes recover point heights.

Arithmetic lines on `Spec 𝓞_F` are described by the data entering the definition of `hdeg`:
the norm `N(I)` of the fractional ideal with `M = I m` and the archimedean norms `‖m‖_σ`.
-/

@[expose] public section

noncomputable section

open Real NumberField

namespace ArithCoh

/-! ## R.01 -/

/-- **R.01 (torsion determinant calibration).** For a nonzero ideal `𝔭` of the ring of integers
of a number field, `log #(𝓞/𝔭^m) = m · log #(𝓞/𝔭)`. In particular, for a prime `𝔭` the finite
module `𝓞/𝔭^m` placed in degree zero has determinant degree `m log N(𝔭)`, and placed in degree
one (where the determinant is inverted) it contributes `-m log N(𝔭)`. -/
theorem torsion_det_calibration {K : Type*} [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K))
    (m : ℕ) :
    Real.log (Nat.card (𝓞 K ⧸ 𝔭 ^ m)) = m * Real.log (Nat.card (𝓞 K ⧸ 𝔭)) ∧
      (-1 : ℝ) ^ 1 * Real.log (Nat.card (𝓞 K ⧸ 𝔭 ^ m)) =
        -(m * Real.log (Nat.card (𝓞 K ⧸ 𝔭))) := by
  have h : (Nat.card (𝓞 K ⧸ 𝔭 ^ m) : ℝ) = (Nat.card (𝓞 K ⧸ 𝔭) : ℝ) ^ m := by
    have := map_pow Ideal.absNorm 𝔭 m
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply] at this
    exact_mod_cast this
  have h1 : Real.log (Nat.card (𝓞 K ⧸ 𝔭 ^ m)) = m * Real.log (Nat.card (𝓞 K ⧸ 𝔭)) := by
    rw [h, Real.log_pow]
  exact ⟨h1, by rw [h1]; ring⟩

/-! ## Arithmetic degree of a metrized line -/

/-- The arithmetic degree `hdeg M = -log N(I) - ∑_σ log ‖m‖_σ` of a metrized line `M = I m`,
from the norm `N(I)` and the archimedean norms of the generator `m`. -/
def lineDeg {ι : Type*} [Fintype ι] (N : ℝ) (nrm : ι → ℝ) : ℝ :=
  -Real.log N - ∑ σ, Real.log (nrm σ)

/-- Changing each archimedean norm by the factor `T_σ⁻¹` adds `∑ log T_σ` to the degree. -/
theorem lineDeg_rescale {ι : Type*} [Fintype ι] (N : ℝ) (nrm T : ι → ℝ)
    (hn : ∀ σ, 0 < nrm σ) (hT : ∀ σ, 0 < T σ) :
    lineDeg N (fun σ => (T σ)⁻¹ * nrm σ) = lineDeg N nrm + ∑ σ, Real.log (T σ) := by
  unfold lineDeg
  have : ∀ σ, Real.log ((T σ)⁻¹ * nrm σ) = Real.log (nrm σ) - Real.log (T σ) := by
    intro σ
    rw [Real.log_mul (inv_ne_zero (hT σ).ne') (hn σ).ne', Real.log_inv]; ring
  simp only [this, Finset.sum_sub_distrib]
  ring

/-- The degree of the `n`-th tensor power `M^n = I^n m^n`. -/
theorem lineDeg_pow {ι : Type*} [Fintype ι] (N : ℝ) (nrm : ι → ℝ) (n : ℕ) :
    lineDeg (N ^ n) (fun σ => nrm σ ^ n) = n * lineDeg N nrm := by
  unfold lineDeg
  simp only [Real.log_pow, ← Finset.mul_sum]
  ring

/-- **R.02 (Quillen Euler realization).** Suppose the `L²` determinant line (ideal norm `N`,
archimedean norms `nrm σ`) satisfies the theta Euler formula with the discriminant correction
`hdeg λ_{L²} = χ_θ + (χ_K/2) log|D_K|` (T.06 with C.02). Then the Quillen line, with norms
`‖·‖_{Q,σ} = T_σ⁻¹ ‖·‖_{L²,σ}`, satisfies `hdeg λ_Q = χ_θ + (χ_K/2) log|D_K| + τ_Q`,
`τ_Q = ∑_σ log T_σ`. -/
theorem quillen_euler {ι : Type*} [Fintype ι] (N : ℝ) (nrm T : ι → ℝ)
    (hn : ∀ σ, 0 < nrm σ) (hT : ∀ σ, 0 < T σ) {χθ χK D : ℝ}
    (heuler : lineDeg N nrm = χθ + χK / 2 * Real.log |D|) :
    lineDeg N (fun σ => (T σ)⁻¹ * nrm σ) =
      χθ + χK / 2 * Real.log |D| + ∑ σ, Real.log (T σ) := by
  rw [lineDeg_rescale N nrm T hn hT, heuler]

/-! ## P.04 -/

/-- **P.04 (point heights from arithmetic-curve Euler values).** Let `χ_θ` be a function of
metrized lines on `Spec 𝓞_F` satisfying the rank-one lattice Riemann–Roch formula
`χ_θ(M) = hdeg M - ½ log|D_F|` (T.03 with C.02). If `M = P^* L̄` has ideal norm `N` and
archimedean norms `nrm`, and `h(P) = hdeg M / [F:ℚ]`, then for every `n ≥ 1`,
`(χ_θ(M^n) - χ_θ(𝓞_F)) / (n [F:ℚ]) = h(P)`. -/
theorem horizontal_probe {ι : Type*} [Fintype ι] (χθ : ℝ → (ι → ℝ) → ℝ) {DF deg : ℝ}
    (hdeg : 0 < deg)
    (hRR : ∀ (N : ℝ) (nrm : ι → ℝ), χθ N nrm = lineDeg N nrm - 1 / 2 * Real.log |DF|)
    (N : ℝ) (nrm : ι → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (χθ (N ^ n) (fun σ => nrm σ ^ n) - χθ 1 (fun _ => 1)) / (n * deg) = lineDeg N nrm / deg := by
  rw [hRR, hRR, lineDeg_pow]
  have h1 : lineDeg (ι := ι) 1 (fun _ => 1) = 0 := by simp [lineDeg]
  rw [h1]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

/-! ## R.03 -/

/-- **R.03 (metric anomaly of the Deligne pairing).** Let `E` be the space of real weights and
`Ω` the space of curvature forms, with the integration pairing `P u ω = ∫ u ω`, the operator
`ddc : E → Ω`, and integration by parts `∫ u dd^c v = ∫ v dd^c u`. Let `ℓ(L, M)` denote the log of
the Deligne-pairing norm, as a function of the curvature forms of the two metrized factors
together with the weights. Suppose the one-variable variation formula (a consequence of the
defining formula of the Deligne metric): changing the norm of the first factor by `e^{-u}`
changes `ℓ` by `-∫ u c₁(M̄)`, and symmetrically for the second factor; and curvature changes by
`c₁(L(u)) = c₁(L) + dd^c u`. Then
`ℓ(L(u), M(v)) - ℓ(L, M) = -∫ u c₁(M̄) - ∫ v c₁(L̄) - ∫ u dd^c v`. -/
theorem deligne_anomaly {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Ω]
    [Module ℝ Ω] (P : E →ₗ[ℝ] Ω →ₗ[ℝ] ℝ) (ddc : E →ₗ[ℝ] Ω)
    (hsymm : ∀ u v, P u (ddc v) = P v (ddc u))
    (ℓ : E → E → ℝ) (c₁L c₁M : Ω)
    (hvarL : ∀ u, ℓ u 0 - ℓ 0 0 = -P u c₁M)
    (hvarM : ∀ u v, ℓ u v - ℓ u 0 = -P v (c₁L + ddc u)) (u v : E) :
    ℓ u v - ℓ 0 0 = -P u c₁M - P v c₁L - P u (ddc v) := by
  have h1 := hvarL u
  have h2 := hvarM u v
  rw [map_add, hsymm v u] at h2
  linarith

end ArithCoh
