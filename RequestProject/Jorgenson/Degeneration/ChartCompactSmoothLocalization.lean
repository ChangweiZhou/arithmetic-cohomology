module
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartWeightedDbarAdjointTest

/-! A produced chart test agrees with an arbitrary smooth coefficient on a
neighborhood of the original test support, including its actual dbar. -/
@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions Topology
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean
variable (Ω : Opens ℂ) (u : 𝓓(Ω,ℂ)) (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v Ω)

def chartCompactSmoothLocalization : 𝓓(Ω,ℂ) :=
  chartSmoothMultiplierTest v hv
    (TestFunction.postcompCLM Complex.ofRealCLM
      (chartCompactTargetCutoff Ω (tsupport u) u.hasCompactSupport u.tsupport_subset))

theorem chartCompactSmoothLocalization_eq_nhds {z : ℂ} (hz : z ∈ tsupport u) :
    (chartCompactSmoothLocalization Ω u v hv : ℂ → ℂ) =ᶠ[𝓝 z] v := by
  have hψ := (chartCompactTargetCutoff_eq_one_nhds Ω (tsupport u)
    u.hasCompactSupport u.tsupport_subset).filter_mono (nhds_le_nhdsSet hz)
  filter_upwards [hψ] with w hw
  change v w * ((chartCompactTargetCutoff Ω (tsupport u) u.hasCompactSupport u.tsupport_subset w : ℝ) : ℂ) = v w
  rw [hw]
  simp

theorem chartCompactSmoothLocalization_eq {z : ℂ} (hz : z ∈ tsupport u) :
    chartCompactSmoothLocalization Ω u v hv z = v z :=
  (chartCompactSmoothLocalization_eq_nhds Ω u v hv hz).eq_of_nhds

theorem chartCompactSmoothLocalization_dbar {z : ℂ} (hz : z ∈ tsupport u) :
    localDbar (chartCompactSmoothLocalization Ω u v hv) z = localDbar v z := by
  unfold localDbar
  rw [(chartCompactSmoothLocalization_eq_nhds Ω u v hv hz).fderiv_eq (𝕜 := ℝ)]

open MeasureTheory
open scoped ComplexConjugate

/-- The original compact chart adjoint identity, in the order used by the
actual global scalar and form Hilbert products. -/
theorem chartCompact_adjoint_pairing (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f g : 𝓓(Ω,ℂ)) :
    (∫ z : ℂ, (H z : ℂ) * star (g z) * chartDbar Ω f z) =
      ∫ z : ℂ, ((A z * H z : ℝ) : ℂ) *
        star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos g z) * f z := by
  have he := congrArg (fun z : ℂ => conj z)
    (chartWeightedDbarAdjointTest_formalAdjoint A H hA hH hApos hHpos f g)
  simp only [← integral_conj, map_mul, Complex.conj_ofReal] at he
  convert he using 1 <;> apply integral_congr_ae <;>
    exact Filter.Eventually.of_forall (fun z => by simp only [starRingEnd_apply, star_star]; ring)

/-- The actual weighted test adjoint preserves compact support. -/
theorem chartLocalizedAdjoint_support (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (g : 𝓓(Ω,ℂ)) :
    tsupport (chartWeightedDbarAdjointTest A H hA hH hApos hHpos g) ⊆ tsupport g := by
  change tsupport (-(chartSmoothMultiplierTest _ _ _ : ℂ → ℂ)) ⊆ _
  rw [tsupport_neg]
  apply (chartSmoothMultiplierTest_support _ _ _).trans
  have hd : tsupport (chartDpartial Ω (chartLineMetricMulTest H hH g)) ⊆
      tsupport (chartLineMetricMulTest H hH g) := by
    change tsupport ((fun D : ℂ →L[ℝ] ℂ =>
      (2 : ℂ)⁻¹ * (D 1 - Complex.I * D Complex.I)) ∘
      fderiv ℝ (chartLineMetricMulTest H hH g)) ⊆ _
    exact (tsupport_comp_subset (by simp) _).trans (tsupport_fderiv_subset ℝ)
  exact hd.trans (chartSmoothMultiplierTest_support _ _ g)

include hv in
/-- Localization removes compact-support restrictions from the second test;
its derivative and the adjoint support are established rather than assumed. -/
theorem chartSmooth_adjoint_pairing (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z) :
    (∫ z : ℂ, (H z : ℂ) * star (chartDbar Ω u z) * localDbar v z) =
      ∫ z : ℂ, ((A z * H z : ℝ) : ℂ) *
        star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos
          (chartDbar Ω u) z) * v z := by
  let k := chartCompactSmoothLocalization Ω u v hv
  have hd := chartDbar_support Ω u
  have ha := (chartLocalizedAdjoint_support Ω A H hA hH hApos hHpos
    (chartDbar Ω u)).trans hd
  calc
    _ = ∫ z : ℂ, (H z : ℂ) * star (chartDbar Ω u z) * chartDbar Ω k z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        by_cases hz : z ∈ tsupport u
        · dsimp only
          simp only [chartDbar_apply]
          rw [show localDbar k z = localDbar v z from
            chartCompactSmoothLocalization_dbar Ω u v hv hz]
        · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hz (hd h))
          simp [hzero])
    _ = _ := (chartCompact_adjoint_pairing Ω A H hA hH hApos hHpos k
      (chartDbar Ω u)).trans (by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        by_cases hz : z ∈ tsupport u
        · dsimp only
          rw [show k z = v z from chartCompactSmoothLocalization_eq Ω u v hv hz]
        · have hzero := image_eq_zero_of_notMem_tsupport (fun h => hz (ha h))
          simp [hzero]))

include hv in
theorem chartSmooth_adjoint_setPairing (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z) :
    (∫ z in (Ω : Set ℂ), (H z : ℂ) * star (chartDbar Ω u z) * localDbar v z) =
      ∫ z in (Ω : Set ℂ), ((A z * H z : ℝ) : ℂ) *
        star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos
          (chartDbar Ω u) z) * v z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    have hd : chartDbar Ω u z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz ((chartDbar Ω u).tsupport_subset h))
    simp [hd])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    have hd : chartWeightedDbarAdjointTest A H hA hH hApos hHpos
        (chartDbar Ω u) z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz ((chartWeightedDbarAdjointTest A H hA hH hApos hHpos
        (chartDbar Ω u)).tsupport_subset h))
    simp [hd])]
  exact chartSmooth_adjoint_pairing Ω u v hv A H hA hH hApos hHpos

end ArithCoh.Jorgenson.Degeneration



