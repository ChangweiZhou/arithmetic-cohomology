module

public import Mathlib

/-!
# Equal Quillen powers do not determine curvature sign (P.06)

We formalize the zonal model of the proof on `ℙ¹_ℂ`. A conjugation-invariant zonal weight is a
function of `x = cos θ ∈ [-1, 1]`; we use polynomial weights `u = p(x)`. With the normalized
Fubini–Study area `ω₀ = dx/2 ∧ dφ/2π` (so `∫ ω₀ = 1`), the operator `dd^c` acts on zonal weights by
`dd^c u = κ · ((1 - x²) u')' · ω₀` for a fixed positive normalization constant `κ`
(the constant `c` of the manuscript). Hence:

* `∫ u ω₀ = ½ ∫_{-1}^1 u dx` (`zMean`);
* the Dirichlet energy `-∫ u dd^c u = -(κ/2) ∫_{-1}^1 u ((1-x²)u')' dx` (`zEnergy`);
* the curvature density of the metric `e^{-u} ‖·‖_{FS}` relative to `ω₀` is `1 + κ((1-x²)u')'`
  (`zDensity`);
* the canonical metric has curvature `-2ω₀`, so the exact relative Riemann–Roch anomaly
  `log(‖·‖_{Q,n,u}/‖·‖_{Q,n,0}) = -n² ∫uω₀ - (n²/2)∫u dd^c u + (n/2) ∫ u c₁(ω)` becomes
  `quillenAnomaly κ n u = -n² mean + (n²/2) energy - n mean`.

The Legendre polynomials `P₁ = x` and `P₂ = (3x² - 1)/2` satisfy `((1-x²)P_j')' = -j(j+1)P_j`.
We exhibit weights `u₊ = a P₁` and `u₋ = b P₂` with the same mean and energy, such that `u₊` has
everywhere positive curvature and `u₋` has negative curvature near the north pole `x = 1`; then
the Quillen norms agree on every power.
-/

@[expose] public section

noncomputable section

open Polynomial Real

namespace ArithCoh

/-- The zonal Laplacian `((1 - x²) u')'`. -/
def zonalLap (p : ℝ[X]) : ℝ[X] := derivative ((1 - X ^ 2) * derivative p)

/-- The mean `∫ u ω₀ = ½ ∫_{-1}^1 u(x) dx` of a zonal weight. -/
def zMean (p : ℝ[X]) : ℝ := 1 / 2 * ∫ x in (-1 : ℝ)..1, p.eval x

/-- The Dirichlet energy `-∫ u dd^c u` of a zonal weight. -/
def zEnergy (κ : ℝ) (p : ℝ[X]) : ℝ :=
  -(κ / 2) * ∫ x in (-1 : ℝ)..1, p.eval x * (zonalLap p).eval x

/-- The curvature density `(ω₀ + dd^c u)/ω₀` of the line metric `e^{-u} ‖·‖_{FS}` on `O(1)`. -/
def zDensity (κ : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ := 1 + κ * (zonalLap p).eval x

/-- The exact Quillen anomaly on `λ(O(n))` for the weight `u`, with `∫ u c₁(ω_{ℙ¹}) = -2∫ u ω₀`. -/
def quillenAnomaly (κ : ℝ) (n : ℕ) (p : ℝ[X]) : ℝ :=
  -(n : ℝ) ^ 2 * zMean p + (n : ℝ) ^ 2 / 2 * zEnergy κ p + n / 2 * (-2 * zMean p)

/-- The anomaly only depends on the mean and the Dirichlet energy. -/
theorem quillenAnomaly_eq_of {κ : ℝ} {p q : ℝ[X]} (hm : zMean p = zMean q)
    (he : zEnergy κ p = zEnergy κ q) (n : ℕ) : quillenAnomaly κ n p = quillenAnomaly κ n q := by
  simp only [quillenAnomaly, hm, he]

lemma integral_quartic (c0 c1 c2 c3 c4 : ℝ) :
    ∫ x in (-1 : ℝ)..1, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
      2 * c0 + 2 * c2 / 3 + 2 * c4 / 5 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4 + c4 * x ^ 5 / 5)]
  · norm_num; ring
  · intro x _
    have := ((((hasDerivAt_id x).const_mul c0).add
      (((hasDerivAt_id x).pow 2).const_mul c1 |>.div_const 2)).add
      (((hasDerivAt_id x).pow 3).const_mul c2 |>.div_const 3)).add
      (((hasDerivAt_id x).pow 4).const_mul c3 |>.div_const 4)
      |>.add (((hasDerivAt_id x).pow 5).const_mul c4 |>.div_const 5)
    convert this using 1
    · simp; ring
  · exact (by fun_prop : Continuous fun x : ℝ =>
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4).intervalIntegrable _ _

/-- The Legendre polynomial `P₂ = (3x² - 1)/2`. -/
def legendreP2 : ℝ[X] := C (3 / 2) * X ^ 2 - C (1 / 2)

lemma zonalLap_eval_P1 (a x : ℝ) : (zonalLap (C a * X)).eval x = -2 * a * x := by
  simp [zonalLap]
  ring

lemma zonalLap_eval_P2 (b x : ℝ) : (zonalLap (C b * legendreP2)).eval x = b * (3 - 9 * x ^ 2) := by
  simp [zonalLap, legendreP2]
  ring

lemma zMean_P1 (a : ℝ) : zMean (C a * X) = 0 := by
  unfold zMean
  have : (fun x : ℝ => (C a * X).eval x) =
      fun x => 0 + a * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
    funext x; simp
  rw [this, integral_quartic]; ring

lemma zMean_P2 (b : ℝ) : zMean (C b * legendreP2) = 0 := by
  unfold zMean
  have : (fun x : ℝ => (C b * legendreP2).eval x) =
      fun x => -b / 2 + 0 * x + 3 * b / 2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
    funext x; simp [legendreP2]; ring
  rw [this, integral_quartic]; ring

lemma zEnergy_P1 (κ a : ℝ) : zEnergy κ (C a * X) = 2 * κ * a ^ 2 / 3 := by
  unfold zEnergy
  have : (fun x : ℝ => (C a * X).eval x * (zonalLap (C a * X)).eval x) =
      fun x => 0 + 0 * x + (-2 * a ^ 2) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
    funext x; rw [zonalLap_eval_P1]; simp; ring
  rw [this, integral_quartic]; ring

lemma zEnergy_P2 (κ b : ℝ) : zEnergy κ (C b * legendreP2) = 6 * κ * b ^ 2 / 5 := by
  unfold zEnergy
  have : (fun x : ℝ => (C b * legendreP2).eval x * (zonalLap (C b * legendreP2)).eval x) =
      fun x => -3 * b ^ 2 / 2 + 0 * x + 9 * b ^ 2 * x ^ 2 + 0 * x ^ 3 +
        (-27 * b ^ 2 / 2) * x ^ 4 := by
    funext x; rw [zonalLap_eval_P2]; simp [legendreP2]; ring
  rw [this, integral_quartic]; ring

/-- **P.06 (equal Quillen powers do not determine curvature sign), zonal model.** For every
normalization constant `κ > 0` there are two zonal weights `u₊ = a P₁` and `u₋ = b P₂` such that
* the Quillen anomalies agree on `λ(O(n))` for every `n`, so the Quillen norms on all powers agree;
* the metric `e^{-u₊}‖·‖_{FS}` has everywhere positive curvature;
* the metric `e^{-u₋}‖·‖_{FS}` has negative curvature on the polar cap `x ∈ (9/10, 1]`. -/
theorem quillen_nogo (κ : ℝ) (hκ : 0 < κ) :
    ∃ a b : ℝ, (∀ n : ℕ, quillenAnomaly κ n (C a * X) = quillenAnomaly κ n (C b * legendreP2)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < zDensity κ (C a * X) x) ∧
      (∀ x ∈ Set.Ioc (9 / 10 : ℝ) 1, zDensity κ (C b * legendreP2) x < 0) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : (2 : ℝ) < √5 := by nlinarith
  refine ⟨1 / (√5 * κ), 1 / (3 * κ), fun n => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · apply quillenAnomaly_eq_of
    · rw [zMean_P1, zMean_P2]
    · rw [zEnergy_P1, zEnergy_P2]
      field_simp
      rw [h5sq]; ring
  · unfold zDensity
    rw [zonalLap_eval_P1]
    have : κ * (-2 * (1 / (√5 * κ)) * x) = -2 * x / √5 := by field_simp
    rw [this]
    have : 2 * x / √5 < 1 := by
      rw [div_lt_one h5]; linarith [hx.2]
    have : -2 * x / √5 = -(2 * x / √5) := by ring
    linarith
  · unfold zDensity
    rw [zonalLap_eval_P2]
    have : κ * (1 / (3 * κ) * (3 - 9 * x ^ 2)) = 1 - 3 * x ^ 2 := by field_simp; ring
    rw [this]
    nlinarith [hx.1]

end ArithCoh
