module

public import RequestProject.Jorgenson.Surface.SpinPolyakovSpectral
public import RequestProject.Jorgenson.Surface.SpinPolyakovLineMetric
public import RequestProject.Jorgenson.Surface.PaperJ

/-!
# The spin (j = ½) Polyakov formula on a `LineAtlas`

Setting: a `LineAtlas` `𝔛` with partition `P`, area density `A` and a line metric `H` which is
the **spin metric** of `A`: `H = 1/√A` in every chart (`IsSpinMetric A H`; on the spin line of a
`SpinAtlas` this is `spinAnalyticMetric`, `surface_spin_metric`). Under `A ↦ A₁ = e^Φ A` the spin
metric moves too, `H ↦ H₁ = 1/√A₁ = e^{-Φ/2} H`: both the mass form `∫ A H |s|²` (by `e^{Φ/2}`)
and the energy form `∫ H |∂̄s|²` (by `e^{-Φ/2}`) change.

## Strategy (Polyakov twice + Hodge star)
With `f = Φ/2`, `A_m = e^{f} A`, `H' = e^{-f} H`:
1. `(A, H) ↦ (A_m, H)`: conformal change of the line (Polyakov,
   `polyakov_surface_curvature_unconditional`);
2. `(A_m, H) ↦ (A_m, H')`: **Hodge-star step**. `H' = (A_m H)⁻¹` is the Serre-dual metric of
   `(A_m, H)` on `K ⊗ S⁻¹ ≅ S`; the conjugate-linear Hodge star `α ↦ H·ᾱ` maps the
   `r`-eigenspace of `∂̄∂̄*` on `S`-valued `(0,1)`-forms at `(A_m, H)` onto the `r`-eigenspace of
   `∂̄*∂̄` on sections at `(A_m, H')`. This multiplicity identity is the hypothesis
   `SpinHodgeStep` (the analogue of the `det_line` field of `LineSerreDual` on X_σ, which is a
   named input there too); from it the whole continued zeta function near `0` agrees
   (`SpinPolyakovSpectral`), so `det'` and `ζ(0)` agree;
3. `(A_m, H') ↦ (e^{f} A_m, H') = (A₁, H₁)`: conformal change again (Polyakov).

The local terms combine (`spin_polyakov_local`): with `Y = ∫ΦK₀dµ₀ − ¼∑∫ΦρΔ_euclΦ`
(`= ∫ Φ · ½(K₀dµ₀ + K₁dµ₁)`, `spinLocal_eq_average`),

  `log det' Δ_S(A₁) − log det' Δ_S(A) = Z₁ + Z₂ + Y/(24π)`,

versus the scalar `log det' Δ_O(A₁) − log det' Δ_O(A) = Δ log vol − Y/(12π)`: ratio `−½`,
i.e. the coefficients `j² − j + 1/6` of Jorgenson's Prop. 1.1 at `j = ½` (`−1/12`) and at `j = 0`
(`1/6`). `Z₁, Z₂` are the zero-mode traces along the two conformal families; they vanish when
`h⁰(S) = 0` (`spin_polyakov_of_noZeroModes`). `ζ_S(0)` is unchanged (`spin_zetaZero_eq`), so
the same formula holds for the paper's `log det(4Δ_S)` (`spin_polyakov_paper`).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.SpinPolyakov

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛)

/-! ### General facts on conformal families -/

/-- `ζ(0)` is invariant under a conformal change with fixed line metric. -/
theorem zetaZero_conformal (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛) :
    Lemma62Surface.zetaZero 𝔛 P (W.conformalArea A 1) H = Lemma62Surface.zetaZero 𝔛 P A H := by
  have hc := (W.polyakov_surface_V P A H (W.uniformSeeley P A H)).2.2
  have hN := complexFibreZeroModeCount_conformal_eq P H A W 1 0
  rw [W.conformalArea_zero_eq A] at hc hN
  unfold Lemma62Surface.zetaZero
  unfold complexFibreZeroModeCount at hN
  rw [hc, hN]

/-- No zero modes at `A` ⇒ the zero-mode trace vanishes along the whole family `e^{uΦ}A`. -/
theorem zeroModeTrace_eq_zero (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0) (u : ℝ) :
    W.zeroModeTrace P A H u = 0 := by
  have hN := complexFibreZeroModeCount_conformal_eq P H A W u 0
  rw [W.conformalArea_zero_eq A] at hN
  unfold complexFibreZeroModeCount at hN
  rw [h0, Nat.cast_zero, Nat.cast_eq_zero,
    complexFibreIntegratedHeatZeroIndex_card_resolventOne] at hN
  rw [W.zeroModeTrace_eq_sum P A H u]
  have : Module.finrank ℂ (complexFibreIntegratedResolventEigenspace 𝔛 P
      (W.conformalArea A u) H 1) = 0 := hN
  exact Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)

theorem integral_zeroModeTrace_eq_zero (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0) :
    ∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u = 0 := by
  simp_rw [zeroModeTrace_eq_zero P A H W h0]
  simp

/-- The number of zero modes is constant along a conformal family. -/
theorem zeroModeCard_conformal (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛) :
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P (W.conformalArea A 1) H)) =
    Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) := by
  have hN := complexFibreZeroModeCount_conformal_eq P H A W 1 0
  rw [W.conformalArea_zero_eq A] at hN
  unfold complexFibreZeroModeCount at hN
  exact_mod_cast hN

/-! ### Spin metrics -/

/-- `H` is the spin metric `ρ^{1/2} = A^{-1/2}` of the area density `A`. -/
def IsSpinMetric (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) : Prop :=
  ∀ i z, H.weight i z = 1 / Real.sqrt (A.weight i z)

theorem sqrt_exp_mul (x a : ℝ) :
    Real.sqrt (Real.exp x * a) = Real.exp (x / 2) * Real.sqrt a := by
  rw [Real.sqrt_mul (Real.exp_pos x).le]
  congr 1
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- The spin metric of `e^Φ A` is `e^{-Φ/2}` times that of `A`: `lineScale (Φ/2) H (−1)`. -/
theorem lineScale_half_eq_of_spin (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛)
    (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁) :
    lineScale (scaleWeight W (1 / 2)) H (-1) = H₁ := by
  apply lineMetric_ext
  funext i z
  rw [lineScale_weight, hH, hH₁, scaleWeight_chart]
  change _ = 1 / Real.sqrt (Real.exp (1 * W.chart i z) * A.weight i z)
  rw [sqrt_exp_mul, one_div_mul_eq_div, ← div_div, div_eq_mul_one_div (1 / Real.exp _)]
  rw [one_div (Real.exp _), ← Real.exp_neg]
  ring_nf

/-- **The Hodge-star step** (named input). For the intermediate data `(A_m, H)`,
`A_m = e^{Φ/2}A`, the dual metric `(A_m H)⁻¹ = e^{-Φ/2}H` (`lineScale (Φ/2) H (−1)`) has the
same positive spectrum: the `r`-eigenspaces of `∂̄∂̄*` on `(0,1)`-forms at `(A_m, H)` and of
`∂̄*∂̄` on sections at `(A_m, (A_m H)⁻¹)` have the same dimension, `r > 0` (conjugate-linear
Hodge star `α ↦ H·ᾱ` and `K ⊗ S⁻¹ ≅ S`, valid on the spin line). -/
def SpinHodgeStep (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛) : Prop :=
  ∀ r : ℝ, 0 < r →
    Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace 𝔛 P
        ((scaleWeight W (1 / 2)).conformalArea A 1) H r) =
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P
        ((scaleWeight W (1 / 2)).conformalArea A 1) (lineScale (scaleWeight W (1 / 2)) H (-1)) r)

/-- The general Hodge-star identity on a line atlas: for every area density `A`, every metric
`H` and every metric `H'` with `H' A H = 1` on the chart targets, the nonzero spectra of `∂̄∂̄*`
at `(A, H)` and of `∂̄*∂̄` at `(A, H')` agree with multiplicity. (On the spin line of a
`SpinAtlas`, `K ⊗ S⁻¹ ≅ S`, this is analytic Serre duality / the Hodge star.) -/
def SpinHodgeStar (𝔛 : LineAtlas 𝔐) (P : ComplexFibreFiniteFramePartition 𝔛) : Prop :=
  ∀ (A : ComplexFibreSmoothAreaDensity 𝔛) (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛),
    (∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      H'.weight i z * (A.weight i z * H.weight i z) = 1) →
    ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace 𝔛 P A H r) =
        Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P A H' r)

theorem SpinHodgeStar.step {P : ComplexFibreFiniteFramePartition 𝔛} (hS : SpinHodgeStar 𝔛 P)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (W : ComplexFibreSmoothWeight 𝔛) (hH : IsSpinMetric A H) : SpinHodgeStep P A H W := by
  refine hS _ H _ fun i z hz => ?_
  have hA := A.positive i z hz
  change Real.exp (-1 * (scaleWeight W (1 / 2)).chart i z) * H.weight i z *
      (Real.exp (1 * (scaleWeight W (1 / 2)).chart i z) * A.weight i z * H.weight i z) = 1
  rw [hH]
  have hs : Real.sqrt (A.weight i z) ^ 2 = A.weight i z := Real.sq_sqrt hA.le
  have hs0 : Real.sqrt (A.weight i z) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have he : Real.exp (-1 * (scaleWeight W (1 / 2)).chart i z) *
      Real.exp (1 * (scaleWeight W (1 / 2)).chart i z) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [neg_one_mul, one_mul] at he ⊢
  field_simp
  rw [he, one_mul, hs]

/-! ### The spin Polyakov formula -/

variable (A : ComplexFibreSmoothAreaDensity 𝔛) (H H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (W : ComplexFibreSmoothWeight 𝔛)

/-- The local quantity `Y = ∫ΦK₀dµ₀ − ¼ ∑_i ∫ Φ_i ρ_i Δ_eucl Φ_i` (`= ∫Φ K₀dµ₀ + ¼∫ΦΔ₀Φ dµ₀`). -/
def spinLocal : ℝ :=
  (complexFibreWeightedCurvatureIntegral 𝔛 P A (W.charts P)).re -
    (W.weightedLaplacianIntegral P (W.charts P)).re / 4

/-- `Y = ½ (∫ΦK₀dµ₀ + ∫ΦK₁dµ₁)`: the average of the curvature integrals at the two ends
(Jorgenson's `∫ φ · ½(c₁(µ₁) + c₁(µ₀))`, up to the factor `−1/2π` relating `c₁` and `K dµ`). -/
theorem spinLocal_eq_average :
    spinLocal P A W =
      ((complexFibreWeightedCurvatureIntegral 𝔛 P A (W.charts P)).re +
        (complexFibreWeightedCurvatureIntegral 𝔛 P (W.conformalArea A 1) (W.charts P)).re) / 2 := by
  rw [W.weightedCurvatureIntegral_conformal P A 1 (W.charts P)
    (fun i => (W.charts_contDiffOn P i).continuousOn)]
  unfold spinLocal
  simp only [Complex.sub_re, Complex.mul_re]
  norm_num
  ring

/-- **The spin Polyakov formula (determinant form).** If `H = A^{-1/2}`, `H₁ = (e^Φ A)^{-1/2}`
and the Hodge-star step holds, then
`log det' Δ(e^Φ A, H₁) − log det' Δ(A, H) = Z₁ + Z₂ + Y/(24π)`,
with `Z₁ = ∫₀¹ Z` along `(e^{uΦ/2}A, H)` and `Z₂ = ∫₀¹ Z` along `(e^{uΦ/2}A_m, e^{-Φ/2}H)`. -/
theorem spin_polyakov (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (hstep : SpinHodgeStep P A H W) :
    Lemma62Surface.logDet 𝔛 P (W.conformalArea A 1) H₁ - Lemma62Surface.logDet 𝔛 P A H =
      (∫ u in (0 : ℝ)..1, (scaleWeight W (1 / 2)).zeroModeTrace P A H u) +
        (∫ u in (0 : ℝ)..1, (scaleWeight W (1 / 2)).zeroModeTrace P
          ((scaleWeight W (1 / 2)).conformalArea A 1)
          (lineScale (scaleWeight W (1 / 2)) H (-1)) u) +
        spinLocal P A W / (24 * Real.pi) := by
  set W2 := scaleWeight W (1 / 2) with hW2
  set Am := W2.conformalArea A 1 with hAm
  set H' := lineScale W2 H (-1) with hH'
  have hφ : ∀ i : P.frames, ContinuousOn (W2.charts P i)
      (complexFibreLineFrameChart 𝔛 i.val).target :=
    fun i => (W2.charts_contDiffOn P i).continuousOn
  -- step 1
  have h1 := W2.polyakov_surface_curvature_unconditional P A H
  -- step 2 (Hodge star)
  have h2 : Lemma62Surface.logDet 𝔛 P Am H = Lemma62Surface.logDet 𝔛 P Am H' :=
    spinPolyakov_logDet_eq_of_zeta_eqOn 𝔛 P Am H 𝔛 P Am H'
      (spinPolyakov_zeta_eqOn_of_finrank_one_eq 𝔛 P Am H 𝔛 P Am H' hstep)
  -- step 3
  have h3 := W2.polyakov_surface_curvature_unconditional P Am H'
  have hend : W2.conformalArea Am 1 = W.conformalArea A 1 := conformalArea_scaleWeight_twice W A
  have hHend : H' = H₁ := lineScale_half_eq_of_spin A H H₁ W hH hH₁
  rw [hend, hHend] at h3
  rw [hHend] at h2
  -- local terms
  have hc : W2.charts P = fun i z => (1 / 2 : ℝ) * W.charts P i z := scaleWeight_charts P W _
  have hC : (complexFibreWeightedCurvatureIntegral 𝔛 P A (W2.charts P)).re =
      (1 / 2) * (complexFibreWeightedCurvatureIntegral 𝔛 P A (W.charts P)).re := by
    rw [hc, weightedCurvatureIntegral_scale, Complex.re_ofReal_mul]
  have hL : (W2.weightedLaplacianIntegral P (W2.charts P)).re =
      (1 / 4) * (W.weightedLaplacianIntegral P (W.charts P)).re := by
    rw [hc, hW2, weightedLaplacianIntegral_scaleWeight, Complex.re_ofReal_mul]
    norm_num
  have hCm : (complexFibreWeightedCurvatureIntegral 𝔛 P Am (W2.charts P)).re =
      (complexFibreWeightedCurvatureIntegral 𝔛 P A (W2.charts P)).re -
        (W2.weightedLaplacianIntegral P (W2.charts P)).re / 2 := by
    rw [hAm, W2.weightedCurvatureIntegral_conformal P A 1 (W2.charts P) hφ]
    simp only [Complex.sub_re, Complex.mul_re]
    norm_num
    ring
  have hLL0 : (complexFibreWeightedHeatLineLogIntegral 𝔛 P H (W2.charts P)).re =
      (complexFibreWeightedCurvatureIntegral 𝔛 P A (W2.charts P)).re := by
    rw [weightedHeatLineLogIntegral_of_spin P A H hH]
  have hLL1 : (complexFibreWeightedHeatLineLogIntegral 𝔛 P H₁ (W2.charts P)).re =
      (complexFibreWeightedHeatLineLogIntegral 𝔛 P H (W2.charts P)).re -
        (W2.weightedLaplacianIntegral P (W2.charts P)).re := by
    rw [← hHend, hH', weightedHeatLineLogIntegral_lineScale P W2 H (-1) _ hφ]
    simp only [Complex.add_re, Complex.mul_re]
    norm_num
    ring
  unfold Lemma62Surface.logDet spinLocal
  rw [hCm, hLL1, hLL0, hC, hL] at h3
  rw [hLL0, hC, hL] at h1
  unfold Lemma62Surface.logDet at h2
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← hAm] at h1
  have key : Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P (W.conformalArea A 1) H₁) -
      Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H) =
      (Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P (W.conformalArea A 1) H₁) -
        Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P Am H₁)) +
      (Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P Am H) -
        Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H)) := by
    rw [h2]; ring
  rw [key, h3, h1, ← hHend]
  field_simp
  ring

/-- `ζ_S(0)` is unchanged under the spin change of metric. -/
theorem spin_zetaZero_eq (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (hstep : SpinHodgeStep P A H W) :
    Lemma62Surface.zetaZero 𝔛 P (W.conformalArea A 1) H₁ = Lemma62Surface.zetaZero 𝔛 P A H := by
  set W2 := scaleWeight W (1 / 2)
  set Am := W2.conformalArea A 1 with hAm
  have h2 : Lemma62Surface.zetaZero 𝔛 P Am H =
      Lemma62Surface.zetaZero 𝔛 P Am (lineScale W2 H (-1)) :=
    spinPolyakov_zetaZero_eq_of_zeta_eqOn 𝔛 P Am H 𝔛 P Am _
      (spinPolyakov_zeta_eqOn_of_finrank_one_eq 𝔛 P Am H 𝔛 P Am _ hstep)
  have h1 := zetaZero_conformal P A H W2
  have h3 := zetaZero_conformal P Am (lineScale W2 H (-1)) W2
  rw [conformalArea_scaleWeight_twice W A, lineScale_half_eq_of_spin A H H₁ W hH hH₁] at h3
  rw [lineScale_half_eq_of_spin A H H₁ W hH hH₁] at h2
  rw [h3, ← h2, h1]

/-- The spin Polyakov formula for the paper's operator `4 Δ_S` (`ζ_S(0)` is invariant). -/
theorem spin_polyakov_paper (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (hstep : SpinHodgeStep P A H W) :
    PaperJ.paperLogDet 𝔛 P (W.conformalArea A 1) H₁ - PaperJ.paperLogDet 𝔛 P A H =
      (∫ u in (0 : ℝ)..1, (scaleWeight W (1 / 2)).zeroModeTrace P A H u) +
        (∫ u in (0 : ℝ)..1, (scaleWeight W (1 / 2)).zeroModeTrace P
          ((scaleWeight W (1 / 2)).conformalArea A 1)
          (lineScale (scaleWeight W (1 / 2)) H (-1)) u) +
        spinLocal P A W / (24 * Real.pi) := by
  rw [PaperJ.paperLogDet_eq, PaperJ.paperLogDet_eq, spin_zetaZero_eq P A H H₁ W hH hH₁ hstep,
    ← spin_polyakov P A H H₁ W hH hH₁ hstep]
  ring

/-- **Spin Polyakov with `h⁰(S) = 0`**: no zero modes at `A` and at `e^Φ A` give
`log det(4Δ_S)(e^Φ A) − log det(4Δ_S)(A) = Y/(24π)`, `Y = ∫Φ·½(K₀dµ₀ + K₁dµ₁)`. -/
theorem spin_polyakov_of_noZeroModes (hH : IsSpinMetric A H)
    (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁) (hstep : SpinHodgeStep P A H W)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P (W.conformalArea A 1) H₁)) = 0) :
    PaperJ.paperLogDet 𝔛 P (W.conformalArea A 1) H₁ - PaperJ.paperLogDet 𝔛 P A H =
      spinLocal P A W / (24 * Real.pi) := by
  rw [spin_polyakov_paper P A H H₁ W hH hH₁ hstep, integral_zeroModeTrace_eq_zero P A H _ h0,
    integral_zeroModeTrace_eq_zero P _ _ _ ?_]
  · ring
  · have hc := zeroModeCard_conformal P ((scaleWeight W (1 / 2)).conformalArea A 1)
      (lineScale (scaleWeight W (1 / 2)) H (-1)) (scaleWeight W (1 / 2))
    rw [conformalArea_scaleWeight_twice W A, lineScale_half_eq_of_spin A H H₁ W hH hH₁] at hc
    rw [lineScale_half_eq_of_spin A H H₁ W hH hH₁, ← hc]
    exact h0₁

end ArithCoh.Archimedean.AtlasPort.SpinPolyakov
