module

public import RequestProject.Archimedean.WentworthLogPolarAnnulus

set_option autoImplicit false

/-! Actual round disks are exhausted in area by the increasing round annuli. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set Filter
open scoped Topology

/-- The complete round disk of physical radius exp b. -/
def roundDisk (b : ℝ) : Set Plane := {z | roundRadius z ≤ Real.exp b}

theorem continuous_roundRadius : Continuous roundRadius := by
  unfold roundRadius
  fun_prop

/-- The Cartesian round disk is compact, by the actual complex-plane homeomorphism. -/
theorem isCompact_roundDisk (b : ℝ) : IsCompact (roundDisk b) := by
  have hn : ∀ z : Plane, ‖Complex.equivRealProdCLM.symm z‖ = roundRadius z := by
    intro z
    rw [Complex.equivRealProdCLM_symm_apply, Complex.norm_def, Complex.normSq_add_mul_I]
    rfl
  have he : roundDisk b = Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp b) := by
    ext z
    simp only [roundDisk, mem_setOf_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right, hn]
  rw [he]
  exact Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

theorem measurableSet_roundAnnulus (a b : ℝ) : MeasurableSet (roundAnnulus a b) := by
  exact (isClosed_le continuous_const continuous_roundRadius).measurableSet.inter
    (isClosed_le continuous_roundRadius continuous_const).measurableSet

/-- Decreasing the logarithmic inner radius increases the actual annulus. -/
theorem monotone_roundAnnulus_nat (b : ℝ) :
    Monotone (fun n : ℕ => roundAnnulus (-(n : ℝ)) b) := by
  intro n m hnm z hz
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hnm))).trans hz.1, hz.2⟩

/-- The increasing annuli cover the disk except for an area-null set. -/
theorem iUnion_roundAnnulus_nat_ae (b : ℝ) :
    (⋃ n : ℕ, roundAnnulus (-(n : ℝ)) b) =ᵐ[volume] roundDisk b := by
  filter_upwards [polarCoord_source_ae_eq_univ] with z hz
  have hs : z ∈ polarCoord.source := hz.mpr (Set.mem_univ z)
  have hr : 0 < roundRadius z := (polarCoord.map_source hs).1
  apply propext
  constructor
  · intro hzu
    rcases mem_iUnion.mp hzu with ⟨n, hzn⟩
    exact hzn.2
  · intro hzd
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (roundRadius z))
    apply mem_iUnion.mpr
    refine ⟨n, ?_, hzd⟩
    exact (Real.le_log_iff_exp_le hr).mp (by linarith)

/-- Actual area integrals converge to the whole-disk integral for every continuous field. -/
theorem tendsto_integral_roundAnnulus_nat {g : Plane → ℝ} (hg : Continuous g) (b : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in roundAnnulus (-(n : ℝ)) b, g z) atTop
      (𝓝 (∫ z in roundDisk b, g z)) := by
  have hi : IntegrableOn g (⋃ n : ℕ, roundAnnulus (-(n : ℝ)) b) :=
    (hg.continuousOn.integrableOn_compact (isCompact_roundDisk b)).mono_set (by
      intro z hz
      rcases mem_iUnion.mp hz with ⟨n, hn⟩
      exact hn.2)
  have h := tendsto_setIntegral_of_monotone (fun n => measurableSet_roundAnnulus _ _)
    (monotone_roundAnnulus_nat b) hi
  rw [setIntegral_congr_set (iUnion_roundAnnulus_nat_ae b)] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar
end
