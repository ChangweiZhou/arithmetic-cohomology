module

public import RequestProject.Jorgenson.ForwardDeligneSerreDualMetric
public import RequestProject.Jorgenson.ForwardDeligneSerreDualGram
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestPairing
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction
public import RequestProject.Archimedean.ComplexFibrePartitionEnergy

/-!
# Analytic Serre duality on X_σ: `H⁰(K ⊗ L⁻¹)` with its L² metric is `H⁰(L')`

With the derivative frame atlas of `omegaAdj` and metric data `(P, A, H)` on `L`, put on
`L' = arithmeticSerreTarget C L hL = ω ⊗ L⁻¹` the gauge-fixed partition `P'`
(`serrePartition`), the area density `A' = A` (`serreArea A`) and the dual metric
`H' = (A H)⁻¹` (`serreMetric A H`). Then the complex-linear identification
`complementaryEquivSerreTargetIntegratedH0 : H⁰(K ⊗ L⁻¹) ≃ H⁰(X_σ, L')` is an **isometry**
from the actual L² metric of the complementary sections (`complementaryL2Pairing P H`,
fibre metric `H⁻¹`, i.e. `Σᵢ ∫ ρᵢ conj(tᵢ) t'ᵢ / Hᵢ`) to the actual integrated `H⁰` metric of
`L'` (`complementaryEquivSerreTarget_inner`):

  `⟪e t, e t'⟫_{H⁰(L', P', A', H')} = Σᵢ ∫ ρᵢ conj(tᵢ) t'ᵢ / Hᵢ`.

The partitions `P` (of `L`) and `P'` (of `L'`) are unrelated; the proof inserts `P'` into the
`L`-side, and localizes each `P'`-summand on its companion chart of `L` (literally the same
chart), using the change-of-variables localization `complexFibreFrameDensity_integral_localization`.

Composed with the degree-one Serre isometry `inner_complementaryEquiv_symm` this is the
**analytic Serre identification** `H¹(X_σ, L) ≅ conj H⁰(X_σ, L')`, isometric for the L² metrics
with the dual data (`h1_inner_eq_serreTarget_inner`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace ArithCoh.Jorgenson.DeligneSerreDual

/-- Bounded continuous-on-an-open multipliers preserve integrability of functions vanishing
off that open set. -/
theorem integrable_continuousOn_mul {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℝ}
    (hg : ContinuousOn g U) (hb : ∀ z ∈ U, |g z| ≤ 1) {F : ℂ → ℂ} (hF : Integrable F)
    (hFz : ∀ z ∉ U, F z = 0) : Integrable (fun z => (g z : ℂ) * F z) := by
  classical
  have hm : AEStronglyMeasurable (U.indicator (fun z => (g z : ℂ))) volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
      ((Complex.continuous_ofReal.comp_continuousOn hg).aestronglyMeasurable hU.measurableSet)
  have hbd : ∀ᵐ z ∂(volume : Measure ℂ), ‖U.indicator (fun z => (g z : ℂ)) z‖ ≤ 1 := by
    refine Eventually.of_forall (fun z => ?_)
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs]
      exact hb z hz
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact zero_le_one
  refine (hF.bdd_mul hm hbd).congr (Eventually.of_forall (fun z => ?_))
  by_cases hz : z ∈ U
  · simp only [Set.indicator_of_mem hz]
  · simp only [Set.indicator_of_notMem hz, hFz z hz, mul_zero]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Ls" => arithmeticSerreTarget C L hL
local notation "χ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth L
local notation "χ'" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL)
local notation "sA" => auxSerre C σ L hL hSmooth Dat
local notation "bA" => auxBase C σ L hL hSmooth Dat
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections
  C.toProjectiveFlatRelativeCurve σ hSmooth L

local instance serreDualIsometryPointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-! ### The forward section on the gauge-fixed frames -/

/-- On a gauge-fixed frame of `L'`, the forward section has the coefficient of `t` in the
companion frame of `L`. -/
theorem fwdRep_auxSerre (t : Comp) (p : ComplexRationalPoint C₀ σ) {z : ℂ}
    (hz : z ∈ (χ' (sA p)).target) :
    fwdRep C σ L hL hSmooth Dat t (sA p) z = t.val (bA p) z := by
  rw [show fwdRep C σ L hL hSmooth Dat t (sA p) z =
      fwdFamily C σ L hL hSmooth Dat t (sA p) ⟨z, hz⟩ from
    fwdRep_eq C σ L hL hSmooth Dat t (sA p) ⟨z, hz⟩]
  unfold fwdFamily
  have hp₀ : (χ' (sA p)).symm z ∈ (χ (bA p)).source := (χ' (sA p)).map_target hz
  rw [fwdValue_local C σ L hL hSmooth Dat t (sA p) _ _ p hp₀, complexLineTransitionAt_self,
    one_mul]
  exact congrArg (t.val (bA p)) ((χ' (sA p)).right_inv hz)

variable (P' : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (arithmeticSerreTarget C L hL))
  (A' : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (arithmeticSerreTarget C L hL))
  (H' : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth
    (arithmeticSerreTarget C L hL))

/-- The smooth section of `L'` underlying `e t ∈ H⁰(L')`. -/
abbrev serreSection (t : Comp) :
    complexFibreOpenSmoothLineZeroSubmodule C₀ σ hSmooth Ls ⊤ :=
  ((complexFibreIntegratedH0EquivSmoothKernel C₀ σ hSmooth Ls P' A' H')
    (complementaryEquivSerreTargetIntegratedH0 C σ L hL hSmooth Dat P' A' H' t)).val

theorem serreSection_eq (t : Comp) :
    serreSection C σ L hL hSmooth Dat P' A' H' t =
      (complexFibreOpenLineZeroTopEquiv C₀ σ hSmooth Ls).symm
        (fwdSmooth C σ L hL hSmooth Dat t) := by
  unfold serreSection complementaryEquivSerreTargetIntegratedH0
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The coefficients of the `L'`-section of `e t` are the forward coefficients. -/
theorem serreSection_coefficient (t : Comp)
    (j : ComplexFibreLineFrameChartIndex C₀ σ Ls) (z : ℂ) :
    complexFibreOriginalLineCoefficient C₀ σ hSmooth Ls
        (serreSection C σ L hL hSmooth Dat P' A' H' t) j z =
      fwdRep C σ L hL hSmooth Dat t j z := by
  classical
  rw [serreSection_eq]
  unfold complexFibreOriginalLineCoefficient fwdRep
  by_cases hz : z ∈ (χ' j).target
  · rw [dif_pos hz, dif_pos hz]
    rfl
  · rw [dif_neg hz, dif_neg hz]

/-! ### Densities on the `L`-charts -/

variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)

/-- The L² density `conj(t_k) t'_k / H_k` of two complementary sections in an `L`-chart. -/
def compDensity (t t' : Comp) (k : ComplexFibreLineFrameChartIndex C₀ σ L) (z : ℂ) : ℂ :=
  conj (t.val k z) * t'.val k z / (H.weight k z : ℂ)

/-- The `L'`-partition weight `j`, read in an `L`-chart (zero off the chart target). -/
def crossWeight (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (χ k).target then P'.weight j ((χ k).symm z) else 0

theorem crossWeight_of_mem (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) {z : ℂ}
    (hz : z ∈ (χ k).target) :
    crossWeight C σ L hL hSmooth P' j k z = P'.weight j ((χ k).symm z) := by
  classical
  unfold crossWeight
  rw [if_pos hz]

theorem crossWeight_of_not_mem (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L)
    {z : ℂ} (hz : z ∉ (χ k).target) : crossWeight C σ L hL hSmooth P' j k z = 0 := by
  classical
  unfold crossWeight
  rw [if_neg hz]

theorem crossWeight_nonneg (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) (z : ℂ) :
    0 ≤ crossWeight C σ L hL hSmooth P' j k z := by
  classical
  unfold crossWeight
  split_ifs
  · exact P'.nonneg j _
  · exact le_refl _

theorem partition_weight_le_one {M : C.X.Modules}
    (Q : ComplexFibreFiniteFramePartition C₀ σ hSmooth M) (j : Q.frames)
    (x : ComplexRationalPoint C₀ σ) : Q.weight j x ≤ 1 := by
  calc Q.weight j x ≤ ∑ k, Q.weight k x :=
        Finset.single_le_sum (fun k _ => Q.nonneg k x) (Finset.mem_univ j)
    _ = 1 := Q.sum_one x

theorem crossWeight_abs_le (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) (z : ℂ) :
    |crossWeight C σ L hL hSmooth P' j k z| ≤ 1 := by
  rw [abs_of_nonneg (crossWeight_nonneg C σ L hL hSmooth P' j k z)]
  by_cases hz : z ∈ (χ k).target
  · rw [crossWeight_of_mem C σ L hL hSmooth P' j k hz]
    exact partition_weight_le_one C σ hSmooth P' j _
  · rw [crossWeight_of_not_mem C σ L hL hSmooth P' j k hz]
    exact zero_le_one

theorem crossWeight_continuousOn (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) :
    ContinuousOn (crossWeight C σ L hL hSmooth P' j k) (χ k).target := by
  have h : ContinuousOn (fun z => P'.weight j ((χ k).symm z)) (χ k).target :=
    (complexFibrePartitionWeight_continuous C₀ σ hSmooth Ls P' j).comp_continuousOn
      (χ k).continuousOn_symm
  exact h.congr (fun z hz => crossWeight_of_mem C σ L hL hSmooth P' j k hz)

theorem crossWeight_sum (k : ComplexFibreLineFrameChartIndex C₀ σ L) {z : ℂ}
    (hz : z ∈ (χ k).target) :
    ∑ j : P'.frames, crossWeight C σ L hL hSmooth P' j k z = 1 := by
  simp only [crossWeight_of_mem C σ L hL hSmooth P' _ k hz]
  exact P'.sum_one _

theorem crossWeight_law (j : P'.frames) (k l : ComplexFibreLineFrameChartIndex C₀ σ L) {z : ℂ}
    (hz : z ∈ ((χ k).symm.trans (χ l)).source) :
    crossWeight C σ L hL hSmooth P' j k z =
      crossWeight C σ L hL hSmooth P' j l (((χ k).symm.trans (χ l)) z) := by
  have hT : ((χ k).symm.trans (χ l)) z ∈ (χ l).target := (χ l).map_source hz.2
  rw [crossWeight_of_mem C σ L hL hSmooth P' j k hz.1,
    crossWeight_of_mem C σ L hL hSmooth P' j l hT]
  exact congrArg (P'.weight j) ((χ l).left_inv hz.2).symm

/-- The complementary density transforms as an area density. -/
theorem compDensity_law (t t' : Comp) (k l : ComplexFibreLineFrameChartIndex C₀ σ L) {z : ℂ}
    (hz : z ∈ ((χ k).symm.trans (χ l)).source) :
    compDensity C σ L hSmooth H t t' k z =
      Complex.normSq (deriv ((χ k).symm.trans (χ l)) z) •
        compDensity C σ L hSmooth H t t' l (((χ k).symm.trans (χ l)) z) := by
  unfold compDensity
  have ht := t.property.2.1 k l z hz
  have ht' := t'.property.2.1 k l z hz
  have hH := H.transition k l z hz
  have hrev := complexFibreLineFrameCoefficient_mul_reverse_transport C₀ σ hSmooth L k l z hz
  have hc := complexFibreLineFrameCoefficient_ne_zero C₀ σ hSmooth L k l z hz
  have hpos := H.positive l _ ((χ l).map_source hz.2)
  rw [ht, ht', hH, show complexFibreLineFrameCoefficient C₀ σ hSmooth L l k
      (((χ k).symm.trans (χ l)) z) = (complexFibreLineFrameCoefficient C₀ σ hSmooth L k l z)⁻¹ from
    (eq_inv_of_mul_eq_one_right hrev)]
  set c := complexFibreLineFrameCoefficient C₀ σ hSmooth L k l z
  set d := deriv ((χ k).symm.trans (χ l)) z
  set h := H.weight l (((χ k).symm.trans (χ l)) z)
  rw [Complex.real_smul]
  have hh : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcc : conj c ≠ 0 := (map_ne_zero _).mpr hc
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, map_inv₀]
  field_simp

omit [NumberField K] in
private theorem density_inverse_metric' (h : ℝ) (a b : ℂ) :
    (h : ℂ) * conj (conj a / (h : ℂ)) * (conj b / (h : ℂ)) = conj b * a / (h : ℂ) := by
  by_cases h0 : (h : ℂ) = 0
  · simp [h0]
  · rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp

/-- The complementary L² density is integrable (it is the form density of the inverse-metric
forms). -/
theorem compDensity_integrable (t t' : Comp) (i : P.frames) :
    Integrable (fun z => (complexFibrePartitionChartWeight C₀ σ hSmooth L P i z : ℂ) *
      compDensity C σ L hSmooth H t t' i.val z) := by
  refine (complexFibreSupportedFormPairingDensity_integrable C₀ σ hSmooth L P H
    (complexFibreComplementaryInverseMetricForm C₀ σ hSmooth L H t')
    (complexFibreComplementaryInverseMetricForm C₀ σ hSmooth L H t) i).congr
    (Eventually.of_forall (fun z => ?_))
  simp only [complexFibreSupportedFormPairingDensity,
    complexFibreComplementaryInverseMetricForm_coefficient, compDensity]
  rw [density_inverse_metric']

theorem compDensity_zero_of_not_mem (t t' : Comp) (k : ComplexFibreLineFrameChartIndex C₀ σ L)
    {z : ℂ} (hz : z ∉ (χ k).target) : compDensity C σ L hSmooth H t t' k z = 0 := by
  unfold compDensity
  rw [t.property.2.2 k z hz, map_zero, zero_mul, zero_div]

/-! ### The isometry -/

local notation "A'" => serreArea C σ L hL hSmooth Dat A
local notation "H'" => serreMetric C σ L hL hSmooth Dat A H

/-- On a gauge-fixed frame of `P'`, the `L'`-density of `e t, e t'` is the `P'`-weight times the
complementary density in the companion `L`-chart. -/
theorem serreDensity_eq (t t' : Comp) (j : P'.frames) (p : ComplexRationalPoint C₀ σ)
    (hp : j.val = sA p) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C₀ σ hSmooth Ls P' A' H'
        (serreSection C σ L hL hSmooth Dat P' A' H' t)
        (serreSection C σ L hL hSmooth Dat P' A' H' t') j z =
      (crossWeight C σ L hL hSmooth P' j (bA p) z : ℂ) * compDensity C σ L hSmooth H t t' (bA p) z := by
  classical
  unfold complexFibreSupportedLinePairingDensity
  rw [serreSection_coefficient, serreSection_coefficient]
  by_cases hz : z ∈ (χ (bA p)).target
  · have hz' : z ∈ (χ' (sA p)).target := hz
    rw [complexFibrePartitionChartWeight_apply C₀ σ hSmooth Ls P' j (by rw [hp]; exact hz'),
      crossWeight_of_mem C σ L hL hSmooth P' j (bA p) hz, hp,
      fwdRep_auxSerre C σ L hL hSmooth Dat t p hz', fwdRep_auxSerre C σ L hL hSmooth Dat t' p hz']
    have hAH := serreArea_mul_serreMetric_auxSerre C σ L hL hSmooth Dat A H p hz'
    rw [hAH]
    unfold compDensity
    rw [Complex.real_smul]
    push_cast
    rw [show (P'.weight j ((χ' (sA p)).symm z)) = P'.weight j ((χ (bA p)).symm z) from rfl]
    simp only [Complex.star_def]
    ring
  · have hz' : z ∉ (χ' j.val).target := by rw [hp]; exact hz
    unfold complexFibrePartitionChartWeight
    rw [if_neg hz', crossWeight_of_not_mem C σ L hL hSmooth P' j (bA p) hz, zero_smul,
      Complex.ofReal_zero, zero_mul]

/-- **The analytic Serre isometry in degree zero.** For a partition `P'` of `L'` by
gauge-fixed frames, the integrated `L'`-pairing (area `A`, metric `(A H)⁻¹`) of the sections
`e t, e t'` is the L² pairing `Σᵢ ∫ ρᵢ conj(tᵢ) t'ᵢ / Hᵢ` of the complementary sections. -/
theorem serreTarget_linePairing_eq (hP' : ∀ j ∈ P'.frames, ∃ p, j = sA p) (t t' : Comp) :
    complexFibreIntegratedLinePairing C₀ σ hSmooth Ls P' A' H'
        (serreSection C σ L hL hSmooth Dat P' A' H' t)
        (serreSection C σ L hL hSmooth Dat P' A' H' t') =
      DeligneSerre.complementaryL2Pairing C₀ σ hSmooth L P H t t' := by
  classical
  -- choose the companion center of each frame of `P'`
  let pt : P'.frames → ComplexRationalPoint C₀ σ := fun j => (hP' j.val j.property).choose
  have hpt : ∀ j : P'.frames, j.val = sA (pt j) := fun j => (hP' j.val j.property).choose_spec
  let ρ := fun (i : P.frames) z => complexFibrePartitionChartWeight C₀ σ hSmooth L P i z
  let q := fun (j : P'.frames) (k : ComplexFibreLineFrameChartIndex C₀ σ L) z =>
    (crossWeight C σ L hL hSmooth P' j k z : ℂ) * compDensity C σ L hSmooth H t t' k z
  -- Step 1: insert the partition `P'` on the `L` side
  have step1 : ∀ i : P.frames, (∫ z, (ρ i z : ℂ) * compDensity C σ L hSmooth H t t' i.val z) =
      ∑ j : P'.frames, ∫ z, (ρ i z : ℂ) * q j i.val z := by
    intro i
    rw [← integral_finset_sum]
    · apply integral_congr_ae
      refine Eventually.of_forall (fun z => ?_)
      dsimp only [q]
      by_cases hz : z ∈ (χ i.val).target
      · have hs := crossWeight_sum C σ L hL hSmooth P' i.val hz
        have hs' : (∑ j : P'.frames, (crossWeight C σ L hL hSmooth P' j i.val z : ℂ)) = 1 := by
          exact_mod_cast hs
        rw [← Finset.mul_sum, ← Finset.sum_mul, hs', one_mul]
      · have h0 : ρ i z = 0 := by
          dsimp only [ρ]
          unfold complexFibrePartitionChartWeight
          rw [if_neg hz]
        simp [h0]
    · intro j _
      have h := integrable_continuousOn_mul (χ i.val).open_target
        (crossWeight_continuousOn C σ L hL hSmooth P' j i.val)
        (fun z _ => crossWeight_abs_le C σ L hL hSmooth P' j i.val z)
        (compDensity_integrable C σ L hSmooth P H t t' i)
        (fun z hz => by
          have h0 : complexFibrePartitionChartWeight C₀ σ hSmooth L P i z = 0 := by
            unfold complexFibrePartitionChartWeight
            rw [if_neg hz]
          rw [h0, Complex.ofReal_zero, zero_mul])
      refine h.congr (Eventually.of_forall (fun z => ?_))
      dsimp only [q, ρ]
      try ring
  -- Step 3: localization of each `P'`-summand on the companion chart
  have step3 : ∀ j : P'.frames, (∑ i : P.frames, ∫ z, (ρ i z : ℂ) * q j i.val z) =
      ∫ z, q j (bA (pt j)) z := by
    intro j
    have hloc := complexFibreFrameDensity_integral_localization C₀ σ hSmooth L P (bA (pt j))
      (q j) ?hcov ?htarget ?hsupport ?hint
    · rw [← hloc]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Complex.real_smul]
      rfl
    case hcov =>
      intro k l z hz
      dsimp only [q]
      rw [crossWeight_law C σ L hL hSmooth P' j k l hz, compDensity_law C σ L hSmooth H t t' k l hz,
        Complex.real_smul, Complex.real_smul]
      ring
    case htarget =>
      intro k z hz
      dsimp only [q]
      rw [crossWeight_of_not_mem C σ L hL hSmooth P' j k hz, Complex.ofReal_zero, zero_mul]
    case hsupport =>
      intro k z hz hnot
      dsimp only [q]
      have hw : P'.weight j ((χ k).symm z) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        have hsrc := P'.support j hs
        rw [hpt j] at hsrc
        exact hnot hsrc
      rw [crossWeight_of_mem C σ L hL hSmooth P' j k hz, hw, Complex.ofReal_zero, zero_mul]
    case hint =>
      intro k
      have hden := complexFibreSupportedLinePairingDensity_integrable C₀ σ hSmooth Ls P' A' H'
        (serreSection C σ L hL hSmooth Dat P' A' H' t)
        (serreSection C σ L hL hSmooth Dat P' A' H' t') j
      have hden' : Integrable (q j (bA (pt j))) := by
        refine hden.congr (Eventually.of_forall (fun z => ?_))
        exact serreDensity_eq C σ L hL hSmooth Dat P' A H t t' j (pt j) (hpt j) z
      have hcont : ContinuousOn (fun z => P.weight k ((χ (bA (pt j))).symm z))
          (χ (bA (pt j))).target :=
        (complexFibrePartitionWeight_continuous C₀ σ hSmooth L P k).comp_continuousOn
          (χ (bA (pt j))).continuousOn_symm
      have h := integrable_continuousOn_mul (χ (bA (pt j))).open_target hcont
        (fun z _ => by
          rw [abs_of_nonneg (P.nonneg k _)]
          exact partition_weight_le_one C σ hSmooth P k _) hden'
        (fun z hz => by
          dsimp only [q]
          rw [crossWeight_of_not_mem C σ L hL hSmooth P' j _ hz, Complex.ofReal_zero, zero_mul])
      refine h.congr (Eventually.of_forall (fun z => ?_))
      simp only [Complex.real_smul]
  -- assemble
  unfold DeligneSerre.complementaryL2Pairing complexFibreIntegratedLinePairing
  have hR : (∑ i : P.frames, ∫ z, (complexFibrePartitionChartWeight C₀ σ hSmooth L P i z : ℂ) *
      (conj (t.val i.val z) * t'.val i.val z / (H.weight i.val z : ℂ))) =
      ∑ i : P.frames, ∫ z, (ρ i z : ℂ) * compDensity C σ L hSmooth H t t' i.val z := rfl
  rw [hR]
  simp_rw [step1]
  rw [Finset.sum_comm]
  simp_rw [step3]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  apply integral_congr_ae
  exact Eventually.of_forall (fun z =>
    serreDensity_eq C σ L hL hSmooth Dat P' A H t t' j (pt j) (hpt j) z)

end ArithCoh.Jorgenson.DeligneSerreDual
