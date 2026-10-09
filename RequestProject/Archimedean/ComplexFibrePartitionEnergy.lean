module

public import RequestProject.Archimedean.ComplexFibrePartitionDbar
public import RequestProject.Archimedean.ComplexFibreFiniteL2Coordinates

/-!
# Local energy estimates against the original line Dolbeault differential

The partition derivative constants are obtained from the actual smooth compact
weights. The right hand side integrates the original coefficient and original
dbar coefficient on the constructed compact coordinate patch. These estimates
do not yet compare different chart measures or prove a global closed range.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem chartWeightedNormSq_add_le {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hpos : ∀ z ∈ Ω, 0 ≤ w z) (f g : 𝓓(Ω, ℂ)) :
    chartWeightedNormSq w (f + g) ≤ 2 * chartWeightedNormSq w f + 2 * chartWeightedNormSq w g := by
  have hp : ∀ z, w z * ‖(f + g) z‖ ^ 2 ≤
      2 * (w z * ‖f z‖ ^ 2) + 2 * (w z * ‖g z‖ ^ 2) := by
    intro z
    by_cases hz : z ∈ Ω
    · change w z * ‖f z + g z‖ ^ 2 ≤ _
      calc
        _ ≤ w z * (2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_add_le _ _) (hpos z hz)
        _ = _ := by ring
    · have hf : f z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hz (f.tsupport_subset ht))
      have hg : g z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hz (g.tsupport_subset ht))
      change w z * ‖f z + g z‖ ^ 2 ≤ _
      simp only [hf, hg, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  have hfi := integrable_weighted_test_norm_sq hw f
  have hgi := integrable_weighted_test_norm_sq hw g
  have hi := integral_mono (integrable_weighted_test_norm_sq hw (f + g))
    ((hfi.const_mul 2).add (hgi.const_mul 2)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul, integral_const_mul] at hi
  exact hi

/-- A supported test coefficient dominated pointwise by an original smooth
coefficient has weighted energy controlled on the compact patch itself. -/
theorem chartWeightedNormSq_le_patch {w : ℂ → ℝ} (hw : ContinuousOn w Ω)
    (hpos : ∀ z ∈ Ω, 0 ≤ w z) {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω)
    (f : 𝓓(Ω, ℂ)) (hs : tsupport f ⊆ T) {F : ℂ → ℂ}
    (hF : ContinuousOn F Ω) {D : ℝ}
    (hb : ∀ z ∈ T, ‖f z‖ ≤ D * ‖F z‖) :
    chartWeightedNormSq w f ≤ D ^ 2 * ∫ z in T, w z * ‖F z‖ ^ 2 := by
  have hcont : ContinuousOn (fun z => w z * ‖F z‖ ^ 2) T :=
    (hw.mono hsub).mul ((hF.mono hsub).norm.pow 2)
  have hi : IntegrableOn (fun z => w z * ‖F z‖ ^ 2) T (volume : Measure ℂ) :=
    ContinuousOn.integrableOn_compact hT hcont
  have hmeas := hT.isClosed.measurableSet
  have hind : Integrable (T.indicator (fun z => w z * ‖F z‖ ^ 2)) :=
    (integrable_indicator_iff hmeas).mpr hi
  have hp : ∀ z, w z * ‖f z‖ ^ 2 ≤
      D ^ 2 * T.indicator (fun y => w y * ‖F y‖ ^ 2) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      have hsq := pow_le_pow_left₀ (norm_nonneg (f z)) (hb z hz) 2
      rw [mul_pow] at hsq
      calc
        _ ≤ w z * (D ^ 2 * ‖F z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hpos z (hsub hz))
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hz]
      have hf := image_eq_zero_of_notMem_tsupport (fun ht => hz (hs ht))
      simp only [hf, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  have hmono := integral_mono (integrable_weighted_test_norm_sq hw f) (hind.const_mul (D ^ 2)) hp
  rw [integral_const_mul, integral_indicator hmeas] at hmono
  exact hmono

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionEnergyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibrePartitionChartWeight_le_one
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) (z : ℂ) :
    complexFibrePartitionChartWeight C σ hSmooth L P i z ≤ 1 := by
  classical
  dsimp only [complexFibrePartitionChartWeight]
  split_ifs
  · calc
      _ ≤ ∑ j, P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) :=
        Finset.single_le_sum (fun j _ => P.nonneg j _) (Finset.mem_univ i)
      _ = 1 := P.sum_one _
  · exact zero_le_one

theorem complexFibrePartitionDbarTest_tsupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    tsupport (complexFibrePartitionDbarTest C σ hSmooth L P i f) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i :=
  (tsupport_smul_subset_left _ _).trans (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

theorem complexFibrePartitionDbarErrorTest_tsupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    tsupport (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  apply tsupport_mul_subset_left.trans
    ((chartDbar_support _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)).trans ?_)
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

theorem complexFibrePartitionCoefficientTest_energy
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    chartWeightedNormSq (H.weight i.val) (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) ≤
      ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ^ 2 := by
  have h := chartWeightedNormSq_le_patch
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (H.smooth i.val).continuousOn (fun z hz => (H.positive i.val z hz).le)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i)
    (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)
    (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P i f)
    (F := complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).1.continuousOn)
    (D := 1)
    (fun z _ => by
      change ‖complexFibrePartitionChartWeight C σ hSmooth L P i z •
        complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ≤
        1 * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖
      rw [norm_smul, Real.norm_of_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)]
      exact mul_le_mul_of_nonneg_right (complexFibrePartitionChartWeight_le_one C σ hSmooth L P i z)
        (norm_nonneg _))
  simpa only [one_pow, one_mul] using h

theorem complexFibrePartitionDbarTest_energy
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    chartWeightedNormSq (H.weight i.val) (complexFibrePartitionDbarTest C σ hSmooth L P i f) ≤
      ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖ ^ 2 := by
  have h := chartWeightedNormSq_le_patch
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (H.smooth i.val).continuousOn (fun z hz => (H.positive i.val z hz).le)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i)
    (complexFibrePartitionDbarTest C σ hSmooth L P i f)
    (complexFibrePartitionDbarTest_tsupport C σ hSmooth L P i f)
    (F := localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val))
    (complexFibreLineZeroRepresentative_dbar_contDiffOn C σ hSmooth L f i.val).continuousOn
    (D := 1)
    (fun z _ => by
      change ‖complexFibrePartitionChartWeight C σ hSmooth L P i z •
        localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖ ≤
        1 * ‖localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖
      rw [norm_smul, Real.norm_of_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)]
      exact mul_le_mul_of_nonneg_right (complexFibrePartitionChartWeight_le_one C σ hSmooth L P i z)
        (norm_nonneg _))
  simpa only [one_pow, one_mul] using h

/-- The error coefficient has an actual uniform constant, independent of the
original section, and its energy is bounded by that section's patch energy. -/
theorem exists_complexFibrePartitionDbarError_energy_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames) :
    ∃ D ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      chartWeightedNormSq (H.weight i.val) (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f) ≤
        D ^ 2 * ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
          H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ^ 2 := by
  let χ := chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)
  obtain ⟨D, hD⟩ := χ.contDiff.continuous.bounded_above_of_compact_support χ.hasCompactSupport
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro f
  apply chartWeightedNormSq_le_patch
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (H.smooth i.val).continuousOn (fun z hz => (H.positive i.val z hz).le)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i)
    (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f)
    (complexFibrePartitionDbarErrorTest_tsupport C σ hSmooth L P i f)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).1.continuousOn)
  intro z _
  change ‖χ z * complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hD z).trans (le_max_left _ _)) (norm_nonneg _)

/-- Local graph energy is controlled by the original dbar coefficient energy
and a proved zeroth-order section coefficient bound on the actual patch. -/
theorem exists_complexFibrePartition_localGarding_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames) :
    ∃ D ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      chartWeightedNormSq (H.weight i.val)
        (chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)) ≤
        2 * (∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
          H.weight i.val z * ‖localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖ ^ 2) +
        2 * D ^ 2 * (∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
          H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ^ 2) := by
  obtain ⟨D, hD, he⟩ := exists_complexFibrePartitionDbarError_energy_bound C σ hSmooth L P H i
  refine ⟨D, hD, ?_⟩
  intro f
  rw [complexFibrePartitionCoefficientTest_dbar_split]
  have ha := chartWeightedNormSq_add_le (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (H.smooth i.val).continuousOn (fun z hz => (H.positive i.val z hz).le)
    (complexFibrePartitionDbarTest C σ hSmooth L P i f)
    (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f)
  have hb := complexFibrePartitionDbarTest_energy C σ hSmooth L P H i f
  have hc := he f
  nlinarith only [ha, hb, hc]

set_option maxHeartbeats 800000 in
/-- Rellich for original global smooth line sections with bounds on their
original coefficient and dbar coefficient patch energies. No bound on a
localized derivative or partition error is supplied as a premise. -/
theorem complexFibreFiniteL2Coordinates_rellich_of_original_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (S : Set (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))
    (M B : P.frames → ℝ)
    (hnorm : ∀ i f, f ∈ S →
      (∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ^ 2) ≤ M i)
    (henergy : ∀ i f, f ∈ S →
      (∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖ ^ 2) ≤ B i) :
    IsCompact (closure (complexFibreFiniteL2Coordinates C σ hSmooth L P '' S)) := by
  choose D hD hb using (fun i : P.frames =>
    exists_complexFibrePartition_localGarding_bound C σ hSmooth L P H i)
  apply complexFibreFiniteL2Coordinates_rellich C σ hSmooth L P H S M
    (fun i => 2 * B i + 2 * D i ^ 2 * M i)
  · intro i f hf
    exact (complexFibrePartitionCoefficientTest_energy C σ hSmooth L P H i f).trans (hnorm i f hf)
  · intro i f hf
    exact (hb i f).trans (add_le_add
      (mul_le_mul_of_nonneg_left (henergy i f hf) (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (hnorm i f hf) (by positivity : 0 ≤ 2 * D i ^ 2)))

end ArithCoh.Archimedean
