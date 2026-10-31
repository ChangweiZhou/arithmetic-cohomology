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

/-- The model main term `T ↦ 1_{T ≥ 1}·T^a`. -/
def faltingsZetaMainTerm (a : ℝ) (T : ℝ) : ℂ :=
  (Set.Ici (1:ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (a : ℂ)) T

theorem faltingsZetaMainTerm_mellin {a : ℝ} {s : ℂ} (hs : a < s.re) :
    mellin (faltingsZetaMainTerm a) (-s) = 1 / (s - a) := by
  unfold mellin faltingsZetaMainTerm
  have hpt : ∀ T ∈ Set.Ioi (0:ℝ),
      (T : ℂ) ^ (-s - 1) • (Set.Ici (1:ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (a : ℂ)) T =
        (Set.Ici (1:ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (-(s - a) - 1)) T := by
    intro T hT
    by_cases h1 : T ∈ Set.Ici (1:ℝ)
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, smul_eq_mul,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hT))]
      congr 1
      ring
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    faltingsZeta_integral_indicator_cpow one_pos (by simp; linarith)]
  simp

theorem faltingsZetaMainTerm_locallyIntegrable {a : ℝ} (ha : 0 < a) :
    LocallyIntegrable (faltingsZetaMainTerm a) :=
  ((Complex.continuous_ofReal_cpow_const (by simpa using ha)).locallyIntegrable).indicator
    measurableSet_Ici

theorem faltingsZetaMainTerm_isBigO_top (a : ℝ) :
    faltingsZetaMainTerm a =O[atTop] (· ^ a) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [faltingsZetaMainTerm, Set.indicator_of_mem (show T ∈ Set.Ici (1:ℝ) from hT),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.ofReal_re, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

theorem faltingsZetaMainTerm_eventually_zero (a : ℝ) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), faltingsZetaMainTerm a T = 0 := by
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0:ℝ) < 1))] with T hT
  rw [faltingsZetaMainTerm, Set.indicator_of_notMem (by simpa using hT)]

/-- The remainder `R(T) = N(T) − c·1_{T≥1}T^a`. -/
def faltingsZetaRemainder (w : ι → ℝ) (c a : ℝ) (T : ℝ) : ℂ :=
  faltingsZetaCountC w T - (c : ℂ) * faltingsZetaMainTerm a T

theorem faltingsZetaRemainder_isBigO_top {c a b C : ℝ}
    (hC : ∀ T : ℝ, 1 ≤ T → |faltingsZetaCount w T - c * T ^ a| ≤ C * T ^ b) :
    faltingsZetaRemainder w c a =O[atTop] (· ^ b) := by
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hT0 : (0:ℝ) ≤ T := by linarith
  have hEq : faltingsZetaRemainder w c a T =
      ((faltingsZetaCount w T - c * T ^ a : ℝ) : ℂ) := by
    rw [faltingsZetaRemainder, faltingsZetaMainTerm,
      Set.indicator_of_mem (show T ∈ Set.Ici (1:ℝ) from hT), faltingsZetaCountC,
      ← Complex.ofReal_cpow hT0]
    push_cast
    ring
  rw [hEq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hT0 _)]
  exact (hC T hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hT0 _))

theorem faltingsZetaRemainder_isBigO_bot (hw : FaltingsZetaLocallyFiniteWeights w)
    (c a b : ℝ) : faltingsZetaRemainder w c a =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (Asymptotics.isBigO_zero (fun t : ℝ => t ^ (-b)) (𝓝[>] (0:ℝ))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [faltingsZetaCount_eventually_zero hw,
    faltingsZetaMainTerm_eventually_zero a] with T hT hP
  simp [faltingsZetaRemainder, faltingsZetaCountC, hT, hP]

theorem faltingsZetaRemainder_locallyIntegrableOn (hw : FaltingsZetaLocallyFiniteWeights w)
    (c : ℝ) {a : ℝ} (ha : 0 < a) :
    LocallyIntegrableOn (faltingsZetaRemainder w c a) (Set.Ioi 0) := by
  have hP : LocallyIntegrableOn (fun T => (c : ℂ) * faltingsZetaMainTerm a T) (Set.Ioi 0) :=
    ((faltingsZetaMainTerm_locallyIntegrable ha).smul (c : ℂ)).locallyIntegrableOn _
  exact (faltingsZetaCountC_locallyIntegrableOn hw).sub hP

/-- `N(T) = O(T^a)` from the power-saving count. -/
theorem FaltingsZetaPowerSavingCount.count_isBigO {c a b : ℝ}
    (h : FaltingsZetaPowerSavingCount w c a b) :
    faltingsZetaCountC w =O[atTop] (· ^ a) := by
  obtain ⟨C, hC⟩ := h.bound
  have hsum : faltingsZetaCountC w =
      fun T => (c : ℂ) * faltingsZetaMainTerm a T + faltingsZetaRemainder w c a T := by
    funext T
    simp [faltingsZetaRemainder]
  rw [hsum]
  refine ((faltingsZetaMainTerm_isBigO_top a).const_mul_left (c : ℂ)).add ?_
  refine (faltingsZetaRemainder_isBigO_top hC).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hT h.b_lt_a.le

/-- From a meromorphic decomposition `F = A/(s − s₀) + G` with `G` continuous at `s₀`, the limit
`(s − s₀)·F(s) → A` from the right half-plane. -/
theorem faltingsZeta_residue_of_decomposition (F G : ℂ → ℂ) (s₀ : ℝ) (A : ℂ)
    (hG : ContinuousAt G (s₀ : ℂ))
    (hF : ∀ s : ℂ, s₀ < s.re → F s = A / (s - s₀) + G s) :
    Tendsto (fun s => (s - s₀) * F s) (𝓝[{s : ℂ | s₀ < s.re}] (s₀ : ℂ)) (𝓝 A) := by
  have hlim : Tendsto (fun s : ℂ => A + (s - s₀) * G s) (𝓝 (s₀ : ℂ))
      (𝓝 (A + ((s₀ : ℂ) - s₀) * G s₀)) :=
    tendsto_const_nhds.add ((tendsto_id.sub tendsto_const_nhds).mul hG)
  rw [sub_self, zero_mul, add_zero] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s - s₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    have : s₀ < s.re := hs
    linarith
  rw [hF s hs]
  field_simp

/-- **Meromorphic continuation with a simple pole.** Under the power-saving count,
`Σ_i w_i^{−s} = a·c/(s − a) + G(s)` for `Re s > a`, with `G` holomorphic on `Re s > b`. -/
theorem faltingsZetaWeightSeries_meromorphic {c a b : ℝ}
    (h : FaltingsZetaPowerSavingCount w c a b) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | b < s.re} ∧
      ∀ s : ℂ, a < s.re →
        faltingsZetaWeightSeries w s = ((a * c : ℝ) : ℂ) / (s - a) + G s := by
  obtain ⟨C, hC⟩ := h.bound
  have hw := h.weights
  have hloc := faltingsZetaRemainder_locallyIntegrableOn hw c h.a_pos
  have htop := faltingsZetaRemainder_isBigO_top hC
  refine ⟨fun s => (c : ℂ) + s * mellin (faltingsZetaRemainder w c a) (-s), ?_, ?_⟩
  · intro s hs
    have hs' : b < s.re := hs
    have hd : DifferentiableAt ℂ (mellin (faltingsZetaRemainder w c a)) (-s) :=
      mellin_differentiableAt_of_isBigO_rpow (a := -b) (b := (-s).re - 1) hloc
        (by simpa using htop) (by simp; linarith)
        (faltingsZetaRemainder_isBigO_bot hw c a _) (by linarith)
    have hd' : DifferentiableAt ℂ (fun s => mellin (faltingsZetaRemainder w c a) (-s)) s :=
      DifferentiableAt.comp (g := mellin (faltingsZetaRemainder w c a))
        (f := fun z : ℂ => -z) s hd differentiableAt_id.neg
    exact ((differentiableAt_const _).add (differentiableAt_id.mul hd')).differentiableWithinAt
  · intro s hs
    have hs0 : 0 < s.re := lt_trans h.a_pos hs
    obtain ⟨-, hF⟩ := faltingsZetaWeightSeries_eq_mellin hw h.a_pos h.count_isBigO hs
    have hConvP : MellinConvergent (faltingsZetaMainTerm a) (-s) :=
      mellinConvergent_of_isBigO_rpow (a := -a) (b := (-s).re - 1)
        ((faltingsZetaMainTerm_locallyIntegrable h.a_pos).locallyIntegrableOn _)
        (by simpa using faltingsZetaMainTerm_isBigO_top a) (by simp; linarith)
        ((Asymptotics.isBigO_zero (fun t : ℝ => t ^ (-((-s).re - 1))) (𝓝[>] (0:ℝ))).congr'
          (by filter_upwards [faltingsZetaMainTerm_eventually_zero a] with T hT; simp [hT])
          EventuallyEq.rfl) (by linarith)
    have hConvR : MellinConvergent (faltingsZetaRemainder w c a) (-s) :=
      mellinConvergent_of_isBigO_rpow (a := -b) (b := (-s).re - 1) hloc
        (by simpa using htop) (by simp; linarith [h.b_lt_a])
        (faltingsZetaRemainder_isBigO_bot hw c a _) (by linarith)
    have hsplit : mellin (faltingsZetaCountC w) (-s) =
        (c : ℂ) * mellin (faltingsZetaMainTerm a) (-s) +
          mellin (faltingsZetaRemainder w c a) (-s) := by
      unfold mellin
      rw [← integral_const_mul, ← integral_add (hConvP.const_mul _) hConvR]
      refine setIntegral_congr_fun measurableSet_Ioi (fun T _ => ?_)
      simp only [faltingsZetaRemainder, smul_eq_mul]
      ring
    have hne : s - a ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    rw [hF, hsplit, faltingsZetaMainTerm_mellin hs]
    push_cast
    field_simp
    ring

/-- **The positive residue.** `(s − a)·Σ_i w_i^{−s} → a·c > 0` as `s → a`, `Re s > a`. -/
theorem faltingsZetaWeightSeries_residue {c a b : ℝ}
    (h : FaltingsZetaPowerSavingCount w c a b) :
    0 < a * c ∧
      Tendsto (fun s => (s - a) * faltingsZetaWeightSeries w s)
        (𝓝[{s : ℂ | a < s.re}] (a : ℂ)) (𝓝 ((a * c : ℝ) : ℂ)) := by
  refine ⟨mul_pos h.a_pos h.c_pos, ?_⟩
  obtain ⟨G, hGd, hG⟩ := faltingsZetaWeightSeries_meromorphic h
  have hopen : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (a : ℂ) ∈ {s : ℂ | b < s.re} := by simpa using h.b_lt_a
  exact faltingsZeta_residue_of_decomposition _ G a _
    ((hGd.differentiableAt (hopen.mem_nhds hmem)).continuousAt) hG

/-! ### Nonvacuity: the rank-one model `ℕ+`, `w(n) = n` (the Riemann zeta function) -/

theorem faltingsZetaLocallyFiniteWeights_pnat :
    FaltingsZetaLocallyFiniteWeights (fun n : ℕ+ => ((n : ℕ) : ℝ)) := by
  refine ⟨fun n => by exact_mod_cast n.pos, fun T => ?_⟩
  refine ((Set.finite_Iic ⌊T⌋₊).preimage (PNat.coe_injective.injOn)).subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact Nat.le_floor hn

theorem faltingsZetaCount_pnat {T : ℝ} (hT : 0 ≤ T) :
    faltingsZetaCount (fun n : ℕ+ => ((n : ℕ) : ℝ)) T = ⌊T⌋₊ := by
  unfold faltingsZetaCount
  have hImg : ((fun n : ℕ+ => (n : ℕ)) '' {n : ℕ+ | ((n : ℕ) : ℝ) ≤ T}) =
      (Finset.Icc 1 ⌊T⌋₊ : Set ℕ) := by
    ext k
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n.pos, Nat.le_floor hn⟩
    · rintro ⟨hk1, hk2⟩
      refine ⟨⟨k, hk1⟩, ?_, rfl⟩
      exact (Nat.le_floor_iff hT).mp hk2
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, hImg, Set.ncard_coe_finset,
    Nat.card_Icc]
  simp

/-- The model `ℕ+` satisfies the power-saving count with `c = 1`, `a = 1`, `b = 0`. -/
theorem faltingsZetaPowerSavingCount_pnat :
    FaltingsZetaPowerSavingCount (fun n : ℕ+ => ((n : ℕ) : ℝ)) 1 1 0 := by
  refine ⟨faltingsZetaLocallyFiniteWeights_pnat, one_pos, one_pos, zero_lt_one, 1, ?_⟩
  intro T hT
  rw [faltingsZetaCount_pnat (by linarith), Real.rpow_one, Real.rpow_zero, one_mul, one_mul,
    abs_le]
  constructor
  · have := Nat.lt_floor_add_one T
    linarith
  · have := Nat.floor_le (show (0:ℝ) ≤ T by linarith)
    linarith

end Abstract

/-! ## Part 2: the fixed-class series on the actual unit-orbit space -/

section FixedClass

open ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]

/-- The p.421 height `λ = Σ_v ε_v·localLog(f, v)` of a unit orbit, read at its chosen
representative. With `localLog (u • f) v = localLog f v + log |u|_v` it does not depend on the
representative (`arithmetic_fixed_class_log_height_well_defined`, `[src]`). -/
def faltingsZetaOrbitHeight (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ)
    (q : arithmeticSectionUnitOrbits (K := K) (M := M)) : ℝ :=
  weightedInfiniteLogMass K (localLog (arithmeticSectionOrbitRep q))

/-- The fixed-class series of p.421: `Σ_{0 ≠ f mod K-units} exp(−s·r·λ(f))`. -/
def faltingsZetaFixedClassSeries
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ) (r : ℝ) (s : ℂ) : ℂ :=
  ∑' q : arithmeticSectionUnitOrbits (K := K) (M := M),
    Complex.exp (-(s * r) * faltingsZetaOrbitHeight localLog q)

/-- **Z07 lattice half, the isolated research-scale input.** The number of unit orbits of
nonzero sections with `exp λ(f) ≤ T` is `c·T^n + O(T^{n−δ})` for some `c > 0`, `δ > 0`. Its
intended instance (M21c) is `M = Γ(X, O(D₀+E))`, `localLog f v = ∫_{X_v} log‖f‖_v dμ_v`,
`n = dim_K Γ(X ⊗_B K, O(D₀+E))`. Not proved here. -/
def FaltingsZetaUnitOrbitCount
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ) (n : ℕ) : Prop :=
  ∃ c δ : ℝ, 0 < δ ∧
    FaltingsZetaPowerSavingCount (fun q => Real.exp (faltingsZetaOrbitHeight localLog q))
      c n (n - δ)

theorem faltingsZeta_exp_eq_cpow (lam : ℝ) (z : ℂ) :
    Complex.exp (-z * lam) = ((Real.exp lam : ℝ) : ℂ) ^ (-z) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp; positivity) (by simp; positivity)]
  ring_nf

/-- **Z07, lattice half (conditional on `FaltingsZetaUnitOrbitCount`).** The fixed-class series
converges absolutely for `Re s > s₀ = n/r`, continues meromorphically to `Re s > (n − δ)/r` with
a single simple pole at `s₀`, and `(s − s₀)·ζ(s) → n·c/r > 0`. -/
theorem faltingsZeta_fixedClass_meromorphic_of_orbitCount
    (localLog : {f : M // f ≠ 0} → NumberField.InfinitePlace K → ℝ)
    {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hCount : FaltingsZetaUnitOrbitCount localLog n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      (∀ s : ℂ, (n : ℝ) / r < s.re →
        Summable (fun q => ‖Complex.exp (-(s * r) * faltingsZetaOrbitHeight localLog q)‖)) ∧
      (∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | ((n : ℝ) - δ) / r < s.re} ∧
        ∀ s : ℂ, (n : ℝ) / r < s.re →
          faltingsZetaFixedClassSeries localLog r s =
            (((n : ℝ) * c / r : ℝ) : ℂ) / (s - ((n : ℝ) / r : ℝ)) + G s) ∧
      0 < (n : ℝ) * c / r ∧
      Tendsto (fun s => (s - ((n : ℝ) / r : ℝ)) * faltingsZetaFixedClassSeries localLog r s)
        (𝓝[{s : ℂ | (n : ℝ) / r < s.re}] (((n : ℝ) / r : ℝ) : ℂ))
        (𝓝 (((n : ℝ) * c / r : ℝ) : ℂ)) := by
  obtain ⟨c, δ, hδ, h⟩ := hCount
  set wq := fun q : arithmeticSectionUnitOrbits (K := K) (M := M) =>
    Real.exp (faltingsZetaOrbitHeight localLog q) with hwq
  have hSeries : ∀ s : ℂ, faltingsZetaFixedClassSeries localLog r s =
      faltingsZetaWeightSeries wq (s * r) := by
    intro s
    unfold faltingsZetaFixedClassSeries faltingsZetaWeightSeries
    exact tsum_congr (fun q => faltingsZeta_exp_eq_cpow _ _)
  have hre : ∀ s : ℂ, (s * r).re = s.re * r := by intro s; simp
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨G₀, hG₀d, hG₀⟩ := faltingsZetaWeightSeries_meromorphic h
  have hDecomp : ∀ s : ℂ, (n : ℝ) / r < s.re →
      faltingsZetaFixedClassSeries localLog r s =
        (((n : ℝ) * c / r : ℝ) : ℂ) / (s - ((n : ℝ) / r : ℝ)) + G₀ (s * r) := by
    intro s hs
    have hs' : (n : ℝ) < (s * r).re := by
      rw [hre]; rwa [div_lt_iff₀ hr] at hs
    rw [hSeries, hG₀ _ hs']
    congr 1
    have hne : s - ((n : ℝ) / r : ℝ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    have hne' : s * r - (n : ℝ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at this
      rw [div_lt_iff₀ hr] at hs
      linarith
    push_cast
    field_simp
  have hGd : DifferentiableOn ℂ (fun s : ℂ => G₀ (s * r)) {s : ℂ | ((n : ℝ) - δ) / r < s.re} := by
    intro s hs
    have hs' : (s * r) ∈ {z : ℂ | (n : ℝ) - δ < z.re} := by
      show (n : ℝ) - δ < (s * r).re
      rw [hre]
      have : ((n : ℝ) - δ) / r < s.re := hs
      rwa [div_lt_iff₀ hr] at this
    have hopen : IsOpen {z : ℂ | (n : ℝ) - δ < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hd := hG₀d.differentiableAt (hopen.mem_nhds hs')
    exact (hd.comp s (differentiableAt_id.mul_const _)).differentiableWithinAt
  refine ⟨c, δ, h.c_pos, hδ, ?_, ⟨fun s => G₀ (s * r), hGd, hDecomp⟩,
    div_pos (mul_pos (by exact_mod_cast h.a_pos) h.c_pos) hr, ?_⟩
  · intro s hs
    have hs' : (n : ℝ) < (s * r).re := by
      rw [hre]; rwa [div_lt_iff₀ hr] at hs
    refine (faltingsZetaWeightSeries_summable h.weights h.a_pos h.count_isBigO hs').congr ?_
    intro q
    rw [faltingsZeta_exp_eq_cpow]
  · have hopen : IsOpen {s : ℂ | ((n : ℝ) - δ) / r < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (((n : ℝ) / r : ℝ) : ℂ) ∈ {s : ℂ | ((n : ℝ) - δ) / r < s.re} := by
      show ((n : ℝ) - δ) / r < (((n : ℝ) / r : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact div_lt_div_of_pos_right (by linarith) hr
    exact faltingsZeta_residue_of_decomposition _ _ ((n : ℝ) / r) _
      ((hGd.differentiableAt (hopen.mem_nhds hmem)).continuousAt) hDecomp

end FixedClass

end ArithCoh.Faltings.Zeta
