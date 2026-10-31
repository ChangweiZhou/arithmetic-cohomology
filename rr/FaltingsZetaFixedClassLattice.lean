module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import RequestProject.Faltings.Calculus.DivisorZetaActualUnitEpstein

@[expose] public section

/-! # Z07, lattice half (Z lane, milestone M21a): from an orbit count to the fixed-class pole

Faltings 1984, §8, p.421 [p✓]: for a fixed divisor class one has to consider

  `Σ_{0 ≠ f mod K-units} exp(−s·r·Σ_{v ∈ S∞} ε_v ∫_{X_v} log‖f‖_v dμ_v)`,

which "converges for `Re(s) > s₀ = (1/r)·dim_K Γ(X ⊗_B K, O(D₀+E))`" and "can be meromorphically
continued to (at least) `Re(s) > s₀ − ε` for some `ε > 0`, with a simple pole at `s₀`".

This file is the **lattice half** of row Z07 (FRR_ROADMAP_NOETHER.md rev 4, §2 and §5, M21a).
It has two parts.

1. **The analytic transfer (proved, no hypotheses beyond the count).** For any family of
   positive weights `w : ι → ℝ` whose counting function `N(T) = #{i | w i ≤ T}` satisfies a
   power-saving asymptotic `|N(T) − c·T^a| ≤ C·T^b` for `T ≥ 1`, with `c > 0`, `0 < a`, `b < a`
   (`FaltingsZetaPowerSavingCount`):
   * `Σ_i w_i^{−s}` converges absolutely for `Re s > a`
     (`faltingsZetaWeightSeries_summable`; only `N(T) = O(T^a)` is used);
   * `Σ_i w_i^{−s} = a·c/(s − a) + G(s)` with `G` holomorphic on `Re s > b`
     (`faltingsZetaWeightSeries_meromorphic`);
   * `(s − a)·Σ_i w_i^{−s} → a·c > 0` as `s → a` from `Re s > a`
     (`faltingsZetaWeightSeries_residue`).
   The proof is the Mellin/Abel identity `Σ_i w_i^{−s} = s·∫_0^∞ N(T) T^{−s−1} dT`
   (`faltingsZetaWeightSeries_eq_mellin`), proved by Tonelli and `integral_tsum`, followed by
   Mathlib's holomorphy of Mellin transforms (`mellin_differentiableAt_of_isBigO_rpow`).

2. **The fixed-class form.** On the actual unit-orbit space of nonzero integral sections
   (`arithmeticSectionUnitOrbits`, from the `[src]` file DivisorZetaUnitOrbitSectionSeries) with the
   paper's height `λ(f) = Σ_v ε_v·localLog f v` (`weightedInfiniteLogMass`), the series of p.421 is
   `faltingsZetaFixedClassSeries`. Its meromorphic continuation to `Re s > s₀ − δ/r` with a simple
   pole at `s₀ = n/r` and positive residue `n·c/r` is
   `faltingsZeta_fixedClass_meromorphic_of_orbitCount`.

## The isolated research-scale input

`FaltingsZetaUnitOrbitCount K M localLog n` is the precise lattice-point statement that is
**not** proved here (roadmap: "count orbits {weight ≤ T} with a power-saving error", 15–40k lines,
research-scale): the number of unit orbits of nonzero sections with `exp λ(f) ≤ T` is
`c·T^n + O(T^{n−δ})` for some `c, δ > 0`. Its intended instance (M21c, row Z07 closing) is the
`O_K`-lattice `Γ(X, O(D₀+E))` inside `Π_{v∈S∞} Γ(X, O(D₀+E)) ⊗ K_v`, with
`localLog f v = ∫_{X_v} log‖f‖_v dμ_v` and `n = dim_K Γ(X ⊗_B K, O(D₀+E))`. The standard route is
a fundamental domain for the unit action (Mathlib's `NumberField.mixedEmbedding.fundamentalCone`
pattern), homogeneity `λ(t·f) = [K:ℚ]·log t + λ(f)`, and a Lipschitz-boundary lattice count. Its
nonvacuity is checked on the rank-one model `ι = ℕ+`, `w = id`
(`faltingsZetaPowerSavingCount_pnat`), where the theorem recovers the pole of `ζ` at 1.

This is the divisor Dirichlet series of decision 9. Nothing here uses the heat-operator
spectral zeta files `Arch/*Zeta*`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NumberField

namespace ArithCoh.Faltings.Zeta

/-! ## Part 1: the abstract analytic transfer -/

section Abstract

variable {ι : Type*}

/-- The counting function `N(T) = #{i | w i ≤ T}` (as a real number). -/
def faltingsZetaCount (w : ι → ℝ) (T : ℝ) : ℝ :=
  (({i | w i ≤ T} : Set ι).ncard : ℝ)

/-- The weight Dirichlet series `Σ_i w_i^{−s}`. -/
def faltingsZetaWeightSeries (w : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' i, ((w i : ℝ) : ℂ) ^ (-s)

/-- A family of positive weights with finite sublevel sets. -/
structure FaltingsZetaLocallyFiniteWeights (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  finite : ∀ T : ℝ, ({i | w i ≤ T} : Set ι).Finite

/-- The power-saving count: `|N(T) − c·T^a| ≤ C·T^b` for `T ≥ 1`, with `c > 0`, `a > 0`, `b < a`.
`c`, `a`, `b` are parameters (not fields), so no field reappears in a conclusion. -/
structure FaltingsZetaPowerSavingCount (w : ι → ℝ) (c a b : ℝ) : Prop where
  weights : FaltingsZetaLocallyFiniteWeights w
  c_pos : 0 < c
  a_pos : 0 < a
  b_lt_a : b < a
  bound : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → |faltingsZetaCount w T - c * T ^ a| ≤ C * T ^ b

variable {w : ι → ℝ}

theorem faltingsZetaCount_mono (hw : FaltingsZetaLocallyFiniteWeights w) :
    Monotone (faltingsZetaCount w) := by
  intro T T' hTT'
  unfold faltingsZetaCount
  exact_mod_cast Set.ncard_le_ncard (fun i (hi : w i ≤ T) => le_trans hi hTT') (hw.finite T')

theorem faltingsZetaCount_nonneg (T : ℝ) : 0 ≤ faltingsZetaCount w T := by
  unfold faltingsZetaCount
  positivity

/-- Near `0` no weight is counted. -/
theorem faltingsZetaCount_eventually_zero (hw : FaltingsZetaLocallyFiniteWeights w) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), faltingsZetaCount w T = 0 := by
  have hAll : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ i ∈ ({i | w i ≤ 1} : Set ι), T < w i := by
    rw [Filter.eventually_all_finite (hw.finite 1)]
    intro i _
    exact nhdsWithin_le_nhds (Iio_mem_nhds (hw.pos i))
  have hOne : ∀ᶠ T in 𝓝[>] (0 : ℝ), T < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [hAll, hOne] with T hT hT1
  have hEmpty : ({i | w i ≤ T} : Set ι) = ∅ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    by_contra hle
    push_neg at hle
    exact absurd (hT i (le_trans hle hT1.le)) (not_lt.mpr hle)
  unfold faltingsZetaCount
  rw [hEmpty, Set.ncard_empty, Nat.cast_zero]

/-- A locally finite family is countable. -/
theorem FaltingsZetaLocallyFiniteWeights.countable (hw : FaltingsZetaLocallyFiniteWeights w) :
    Countable ι := by
  have hUniv : (Set.univ : Set ι) = ⋃ n : ℕ, {i | w i ≤ n} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact exists_nat_ge (w i)
  have hc : (Set.univ : Set ι).Countable := by
    rw [hUniv]
    exact Set.countable_iUnion (fun n => (hw.finite n).countable)
  exact Set.countable_univ_iff.mp hc

/-- `Σ' i, (if w i ≤ T then v else 0) = N(T) • v`. -/
theorem faltingsZeta_tsum_ite_le {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (hw : FaltingsZetaLocallyFiniteWeights w) (T : ℝ) (v : M) :
    (∑' i, if w i ≤ T then v else 0) = ({i | w i ≤ T} : Set ι).ncard • v := by
  classical
  rw [tsum_eq_sum (s := (hw.finite T).toFinset)]
  · calc (∑ b ∈ (hw.finite T).toFinset, if w b ≤ T then v else 0)
          = ∑ _b ∈ (hw.finite T).toFinset, v :=
            Finset.sum_congr rfl (fun i hi => if_pos ((hw.finite T).mem_toFinset.mp hi))
      _ = _ := by rw [Finset.sum_const, Set.ncard_eq_toFinset_card _ (hw.finite T)]
  · intro i hi
    rw [if_neg]
    simpa using hi

/-- Complex form of the counting identity. -/
theorem faltingsZeta_tsum_indicator_cpow (hw : FaltingsZetaLocallyFiniteWeights w)
    (s : ℂ) (T : ℝ) :
    (∑' i, (Set.Ici (w i)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T) =
      (faltingsZetaCount w T : ℂ) * (T : ℂ) ^ (-s - 1) := by
  have h : ∀ i, (Set.Ici (w i)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T =
      if w i ≤ T then (T : ℂ) ^ (-s - 1) else 0 := by
    intro i
    simp only [Set.indicator_apply, Set.mem_Ici]
  simp_rw [h]
  rw [faltingsZeta_tsum_ite_le hw T, nsmul_eq_mul]
  unfold faltingsZetaCount
  push_cast
  rfl

/-- Extended-norm form of the counting identity. -/
theorem faltingsZeta_tsum_enorm_indicator (hw : FaltingsZetaLocallyFiniteWeights w)
    (s : ℂ) (T : ℝ) :
    (∑' i, ‖(Set.Ici (w i)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T‖ₑ) =
      ‖(T : ℂ) ^ (-s - 1) • (faltingsZetaCount w T : ℂ)‖ₑ := by
  have h : ∀ i, ‖(Set.Ici (w i)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T‖ₑ =
      if w i ≤ T then ‖(T : ℂ) ^ (-s - 1)‖ₑ else 0 := by
    intro i
    by_cases hi : w i ≤ T
    · rw [if_pos hi, Set.indicator_of_mem (by simpa using hi)]
    · rw [if_neg hi, Set.indicator_of_notMem (by simpa using hi), enorm_zero]
  simp_rw [h]
  rw [faltingsZeta_tsum_ite_le hw T, nsmul_eq_mul, smul_eq_mul, enorm_mul, mul_comm]
  congr 1
  unfold faltingsZetaCount
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_natCast, ENNReal.ofReal_natCast]

/-- `∫⁻_{T>0} ‖1_{T ≥ x} T^{−s−1}‖ = x^{−σ}/σ` for `x > 0`, `σ = Re s > 0`. -/
theorem faltingsZeta_lintegral_indicator_cpow {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    (∫⁻ T in Set.Ioi (0 : ℝ),
        ‖(Set.Ici x).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T‖ₑ) =
      ENNReal.ofReal (x ^ (-s.re) / s.re) := by
  have hpt : ∀ T, ‖(Set.Ici x).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T‖ₑ =
      (Set.Ici x).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (-s.re - 1))) T := by
    intro T
    by_cases hT : T ∈ Set.Ici x
    · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT, ← ofReal_norm_eq_enorm,
        Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hx hT)]
      congr 2
    · rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hT, enorm_zero]
  have hsub : Set.Ici x ⊆ Set.Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le hx ht
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_left.mpr hsub,
    ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hx
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hx]
    congr 1
    rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_trans hx.le (le_of_lt ht)) _

/-- `∫_{T>0} 1_{T ≥ x} T^{−s−1} = x^{−s}/s` for `x > 0`, `Re s > 0`. -/
theorem faltingsZeta_integral_indicator_cpow {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    (∫ T in Set.Ioi (0 : ℝ), (Set.Ici x).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) T) =
      (x : ℂ) ^ (-s) / s := by
  have hsub : Set.Ici x ⊆ Set.Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le hx ht
  rw [setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr hsub,
    integral_Ici_eq_integral_Ioi,
    integral_Ioi_cpow_of_lt (by simp; linarith) hx]
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  rw [show -s - 1 + 1 = -s by ring, neg_div_neg_eq]

/-- The count, as a complex function. -/
def faltingsZetaCountC (w : ι → ℝ) (T : ℝ) : ℂ := (faltingsZetaCount w T : ℂ)

theorem faltingsZetaCountC_locallyIntegrableOn (hw : FaltingsZetaLocallyFiniteWeights w) :
    LocallyIntegrableOn (faltingsZetaCountC w) (Set.Ioi 0) := by
  have hR : LocallyIntegrable (faltingsZetaCount w) :=
    (faltingsZetaCount_mono hw).locallyIntegrable
  have hC : LocallyIntegrable (faltingsZetaCountC w) := fun x => by
    obtain ⟨U, hU, hInt⟩ := hR x
    exact ⟨U, hU, hInt.ofReal⟩
  exact hC.locallyIntegrableOn _

theorem faltingsZetaCountC_isBigO_bot (hw : FaltingsZetaLocallyFiniteWeights w) (b : ℝ) :
    faltingsZetaCountC w =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (Asymptotics.isBigO_zero (fun t : ℝ => t ^ (-b)) (𝓝[>] (0:ℝ))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [faltingsZetaCount_eventually_zero hw] with T hT
  simp [faltingsZetaCountC, hT]

/-- **Absolute convergence and the Mellin/Abel identity.** If `N(T) = O(T^a)` then for
`Re s > a > 0`: `Σ_i ‖w_i^{−s}‖ < ∞` and `Σ_i w_i^{−s} = s·mellin N (−s)`. -/
theorem faltingsZetaWeightSeries_eq_mellin (hw : FaltingsZetaLocallyFiniteWeights w)
    {a : ℝ} (ha : 0 < a) (hTop : faltingsZetaCountC w =O[atTop] (· ^ a))
    {s : ℂ} (hs : a < s.re) :
    Summable (fun i => ‖((w i : ℝ) : ℂ) ^ (-s)‖) ∧
      faltingsZetaWeightSeries w s = s * mellin (faltingsZetaCountC w) (-s) := by
  haveI := hw.countable
  have hs0 : 0 < s.re := lt_trans ha hs
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  -- Mellin convergence of the count at `-s`.
  have hConv : MellinConvergent (faltingsZetaCountC w) (-s) := by
    refine mellinConvergent_of_isBigO_rpow (a := -a) (b := (-s).re - 1)
      (faltingsZetaCountC_locallyIntegrableOn hw) ?_ (by simp; linarith)
      (faltingsZetaCountC_isBigO_bot hw _) (by linarith)
    simpa using hTop
  let g : ι → ℝ → ℂ := fun i => (Set.Ici (w i)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1))
  have hmeas : ∀ i, AEStronglyMeasurable (g i) (volume.restrict (Set.Ioi (0:ℝ))) := by
    intro i
    exact ((Complex.measurable_ofReal.pow_const _).indicator measurableSet_Ici).aestronglyMeasurable
  have hLint : (∑' i, ∫⁻ T in Set.Ioi (0:ℝ), ‖g i T‖ₑ) ≠ ∞ := by
    rw [← lintegral_tsum (fun i => (hmeas i).enorm)]
    have hpt : ∀ T, (∑' i, ‖g i T‖ₑ) =
        ‖(T : ℂ) ^ (-s - 1) • faltingsZetaCountC w T‖ₑ :=
      faltingsZeta_tsum_enorm_indicator hw s
    simp_rw [hpt]
    exact (hConv.2).ne
  have hEach : ∀ i, (∫⁻ T in Set.Ioi (0:ℝ), ‖g i T‖ₑ) =
      ENNReal.ofReal ((w i) ^ (-s.re) / s.re) :=
    fun i => faltingsZeta_lintegral_indicator_cpow (hw.pos i) hs0
  -- absolute convergence
  have hSumReal : Summable (fun i => (w i) ^ (-s.re) / s.re) := by
    have h := ENNReal.summable_toReal (f := fun i => ∫⁻ T in Set.Ioi (0:ℝ), ‖g i T‖ₑ) hLint
    refine h.congr (fun i => ?_)
    show (∫⁻ T in Set.Ioi (0:ℝ), ‖g i T‖ₑ).toReal = _
    rw [hEach i, ENNReal.toReal_ofReal]
    exact div_nonneg (Real.rpow_nonneg (hw.pos i).le _) hs0.le
  have hSumNorm : Summable (fun i => ‖((w i : ℝ) : ℂ) ^ (-s)‖) := by
    refine (hSumReal.mul_left s.re).congr (fun i => ?_)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hw.pos i)]
    field_simp
    simp
  refine ⟨hSumNorm, ?_⟩
  -- the identity
  have hInt := integral_tsum hmeas hLint
  have hLeft : (∫ T in Set.Ioi (0:ℝ), ∑' i, g i T) = mellin (faltingsZetaCountC w) (-s) := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun T _ => ?_)
    rw [faltingsZeta_tsum_indicator_cpow hw s T, smul_eq_mul, mul_comm]
    rfl
  have hRight : (∑' i, ∫ T in Set.Ioi (0:ℝ), g i T) =
      (∑' i, ((w i : ℝ) : ℂ) ^ (-s)) / s := by
    simp_rw [g, faltingsZeta_integral_indicator_cpow (hw.pos _) hs0]
    rw [tsum_div_const]
  rw [hLeft, hRight] at hInt
  unfold faltingsZetaWeightSeries
  rw [hInt]
  field_simp

/-- **Absolute convergence for `Re s > a`** from `N(T) = O(T^a)` alone (used for Z08). -/
theorem faltingsZetaWeightSeries_summable (hw : FaltingsZetaLocallyFiniteWeights w)
    {a : ℝ} (ha : 0 < a) (hTop : faltingsZetaCountC w =O[atTop] (· ^ a))
    {s : ℂ} (hs : a < s.re) :
    Summable (fun i => ‖((w i : ℝ) : ℂ) ^ (-s)‖) :=
  (faltingsZetaWeightSeries_eq_mellin hw ha hTop hs).1

end Abstract

end ArithCoh.Faltings.Zeta
