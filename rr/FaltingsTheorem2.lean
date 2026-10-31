import FaltingsTheorem2Volume
import FaltingsTheorem2GreenSum

/-! # Faltings' Theorem 2 on `X_σ` (M17, roadmap row T2)

Faltings, *Calculus on arithmetic surfaces*, p. 398 [p✓]:

> **Theorem 2.** For `ε > 0` there exists a constant `d(ε)`, such that for any line bundle `L` of
> degree `d ≥ d(ε)`, we have `Vol({f ∈ Γ(X, L) : ∫ ‖f‖² dμ ≤ 1}) ≥ exp(−ε d²)`.

The proof (pp. 398–400) has three parts, each built in its own file:
* T2-a (`FaltingsTheorem2Volume`): from the Andreief identity `∫ ‖det f_j(P_k)‖² = r!` and
  Theorem 1's change-of-volume identity (★) along `Γ(X, L) ≅ ⊕_j L[P_j]`,
  `1/V(L) = π^{−r} ∫ v(P)⁻¹ Π_{j≠k} G(P_j, P_k) dμ^r`, so
  `V(L) ≥ c · π^r / (sup Π_{j≠k} G · μ(X)^r)` when `v ≥ c`;
* T2-b (`arakelovMJR`): the smoothing kernels and the Claim `g ≤ (1−ε) g̃_n + ε + ε sup g`;
* the sup bound (`FaltingsTheorem2GreenSum`): `Π_{j≠k} G(P_j, P_k) ≤ exp(ε r² + C r)`.

**Hypotheses that remain** (all are outputs of Theorem 1, roadmap rows T1-iii, T1-U, T1-Θ, D02 of
other lanes; none is a claim of Theorem 2 itself):
* the field `theorem1` of `FaltingsT2VolumeData`: identity (★) for the Theorem-1 volume on
  `Γ(X_σ, L)` at general points;
* the uniform lower bound `c ≤ v(P)` ("as `v(P₁, …, P_r)` comes from a metric on `O(−Θ)` (as shown in
  the proof of Theorem 1), it is bounded below by a positive constant independent of `L` and `r`").
The constant `d(ε)` produced here depends only on `ε`, `c` and `(X_σ, μ)`, not on `L`: the
quantifier over the data `S` (that is, over `L`) comes after `d₀`.

`μ` is the area measure of any smooth area density `A` on a preconnected `X_σ`; in particular
`A = arakelovMuAr` (`μ_Ar`, rr/FaltingsArakelovAdmissibleOmegaFinal.lean).

Proved here:
* **`faltingsTheorem2`**: the statement above, with `r = h⁰(L) ≤ d` (for `H¹ = 0` and `g ≥ 1`,
  `r = d + 1 − g ≤ d`);
* `faltingsTheorem2_of_genus`: the same with `r + g = d + 1`, `1 ≤ g`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction
namespace ArithCoh.Faltings.Theorem2

/-- The final real estimate: `c π^r / (exp(ε/2 · r² + C r) m^r) ≥ exp(−ε d²)` eventually in `d`,
uniformly in `r ≤ d`. -/
theorem faltingsT2_final_estimate (ε c Cε m : ℝ) (hε : 0 < ε) (hc : 0 < c) (hm : 0 < m) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r : ℕ, r ≤ d →
      Real.exp (-(ε * (d : ℝ) ^ 2)) ≤
        c * Real.pi ^ r / (Real.exp (ε / 2 * (r : ℝ) ^ 2 + Cε * r) * m ^ r) := by
  set K₁ := |Cε| + |Real.log m|
  set K₀ := |Real.log c|
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (2 * (K₁ + K₀) / ε + 1)
  refine ⟨d₀, fun d hd r hrd => ?_⟩
  have hdR : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₀ : 0 ≤ K₀ := abs_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by
    have : 0 ≤ 2 * (K₁ + K₀) / ε := by positivity
    linarith
  have hlarge : 2 * (K₁ + K₀) ≤ ε * d := by
    have h1 : 2 * (K₁ + K₀) / ε < d := by linarith
    exact le_of_lt ((div_lt_iff₀ hε).mp h1) |>.trans (by rw [mul_comm])
  -- rewrite the right side as one exponential
  have hpos : 0 < Real.exp (ε / 2 * (r : ℝ) ^ 2 + Cε * r) * m ^ r := by positivity
  have hrhs : c * Real.pi ^ r / (Real.exp (ε / 2 * (r : ℝ) ^ 2 + Cε * r) * m ^ r) =
      Real.exp (Real.log c + r * Real.log Real.pi - (ε / 2 * (r : ℝ) ^ 2 + Cε * r) -
        r * Real.log m) := by
    have e1 : Real.exp (r * Real.log Real.pi) = Real.pi ^ r := by
      rw [Real.exp_nat_mul, Real.exp_log Real.pi_pos]
    have e2 : Real.exp (r * Real.log m) = m ^ r := by
      rw [Real.exp_nat_mul, Real.exp_log hm]
    have e3 : Real.exp (Real.log c + r * Real.log Real.pi - (ε / 2 * (r : ℝ) ^ 2 + Cε * r) -
        r * Real.log m) = Real.exp (Real.log c) * Real.exp (r * Real.log Real.pi) /
          Real.exp (ε / 2 * (r : ℝ) ^ 2 + Cε * r) / Real.exp (r * Real.log m) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_add]
    rw [e3, Real.exp_log hc, e1, e2, div_div]
  rw [hrhs, Real.exp_le_exp]
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h1 : 0 ≤ (r : ℝ) * Real.log Real.pi := mul_nonneg hr0 hlogpi
  have h2 : ε / 2 * (r : ℝ) ^ 2 ≤ ε / 2 * (d : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR 2) (by linarith)
  have h3 : Cε * r + r * Real.log m ≤ K₁ * d := by
    have : Cε * r + r * Real.log m ≤ |Cε| * r + r * |Real.log m| := by
      have := le_abs_self Cε; have := le_abs_self (Real.log m)
      nlinarith
    have : |Cε| * r + r * |Real.log m| = K₁ * r := by ring
    nlinarith
  have h4 : -K₀ ≤ Real.log c := neg_abs_le _
  have h5 : K₁ * d + K₀ ≤ ε / 2 * (d : ℝ) ^ 2 := by
    have : K₀ ≤ K₀ * d := le_mul_of_one_le_right hK₀ hd1
    nlinarith
  nlinarith

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsT2PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance faltingsT2PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "Gr" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

local instance faltingsT2AreaFinite : IsFiniteMeasure μA :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth _ P A

theorem faltingsT2_green_pos (x y : ComplexRationalPoint C σ) (hxy : x ≠ y) : 0 < Gr x y :=
  complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected x y hxy.symm

/-- `μ_A(X_σ) > 0`: forced by any orthonormal family of positive length. -/
theorem faltingsT2_area_pos {r : ℕ} (hr : 0 < r) (S : FaltingsT2VolumeData μA Gr r) :
    0 < (μA).real univ := by
  rcases (measureReal_nonneg (μ := μA) (s := univ)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : μA = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have := (measureReal_eq_zero_iff (μ := μA) (s := univ)).mp h.symm
      exact this
    have h1 := S.orthonormal ⟨0, hr⟩ ⟨0, hr⟩
    obtain ⟨f, hf⟩ : ∃ f, f = S.φ ⟨0, hr⟩ := ⟨_, rfl⟩
    rw [← hf, if_pos rfl] at h1
    rw [hz, integral_zero_measure] at h1
    exact zero_ne_one h1

/-- **Faltings' Theorem 2** (p. 398). For every `ε > 0` and every lower bound `c > 0` of the
Theorem-1 number `v` there is `d₀` such that for every line bundle with data `S` (rank `r ≥ 1`,
`r ≤ d`) and every `d ≥ d₀`: `Vol{f ∈ Γ(X_σ, L) : ∫ ‖f‖² dμ ≤ 1} ≥ exp(−ε d²)`. -/
theorem faltingsTheorem2 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (r : ℕ), 0 < r → r ≤ d →
      ∀ S : FaltingsT2VolumeData μA Gr r,
        (∀ Q, (faltingsT2EvalMatrix S.φ Q).det ≠ 0 → c ≤ S.v Q) →
        Real.exp (-(ε * (d : ℝ) ^ 2)) ≤ faltingsT2Volume μA Gr S := by
  obtain ⟨Cε, hCε⟩ := faltingsT2_greenProduct_le C σ hSmooth P A hConnected (ε / 2) (by linarith)
  -- the area is positive (it is the same for every `S`)
  by_cases hm : 0 < (μA).real univ
  · obtain ⟨d₀, hd₀⟩ := faltingsT2_final_estimate ε c Cε ((μA).real univ) hε hc hm
    refine ⟨d₀, fun d hd r hr hrd S hv => ?_⟩
    refine (hd₀ d hd r hrd).trans ?_
    have hlow := faltingsT2_volume_lower (faltingsT2_green_pos C σ hSmooth P A hConnected) hr S hc hv
      (B := Real.exp (ε / 2 * (r : ℝ) ^ 2 + Cε * r)) (fun Q hQ => hCε r Q hQ) hm
    convert hlow using 2
  · refine ⟨0, fun d _ r hr _ S _ => absurd (faltingsT2_area_pos C σ hSmooth P A hConnected hr S) hm⟩

/-- **Theorem 2 in Faltings' normalization `deg L = r + g − 1`, `g ≥ 1`.** -/
theorem faltingsTheorem2_of_genus (g : ℕ) (hg : 1 ≤ g) (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (r : ℕ), 0 < r → r + g = d + 1 →
      ∀ S : FaltingsT2VolumeData μA Gr r,
        (∀ Q, (faltingsT2EvalMatrix S.φ Q).det ≠ 0 → c ≤ S.v Q) →
        Real.exp (-(ε * (d : ℝ) ^ 2)) ≤ faltingsT2Volume μA Gr S := by
  obtain ⟨d₀, h⟩ := faltingsTheorem2 C σ hSmooth P A hConnected ε hε c hc
  exact ⟨d₀, fun d hd r hr hrg S hv => h d hd r hr (by omega) S hv⟩

end Surface
end ArithCoh.Faltings.Theorem2
