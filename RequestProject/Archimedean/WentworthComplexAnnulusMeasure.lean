module

public import RequestProject.Archimedean.ComplexFibreRealDiskAreaAnchor
public import RequestProject.Archimedean.WentworthComplexDiskIntegral
public import RequestProject.Archimedean.WentworthDiskExhaustion

set_option autoImplicit false

/-!
# Genuine closed annuli in the original complex coordinate chart

The local trace of an exterior harmonic realization will be compared to
the completed minimizer using ONLY the annular neighborhood on which
their scalar-area L² inputs actually agree. Therefore we first construct
a literal complex annulus, its compactness, its inclusion in the original
coordinate disk, and the exact Euclidean-product-Lebesgue change of
variables for the actual Cartesian log-polar annulus.

No a.e. boundary-null premise and no abstract chart measure appear.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- The physical closed round annulus in ℂ, with LOGARITHMIC endpoints. -/
def closedComplexAnnulus (s t : ℝ) : Set ℂ :=
  {z | Real.exp s ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp t}

theorem closedComplexAnnulus_isClosed (s t : ℝ) :
    IsClosed (closedComplexAnnulus s t) := by
  unfold closedComplexAnnulus
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem closedComplexAnnulus_subset_closedDisk (s t : ℝ) :
    closedComplexAnnulus s t ⊆ Metric.closedBall (0 : ℂ) (Real.exp t) := by
  intro z hz
  exact (Metric.mem_closedBall).mpr (by
    simpa only [dist_zero_right] using hz.2)

theorem closedComplexAnnulus_isCompact (s t : ℝ) :
    IsCompact (closedComplexAnnulus s t) :=
  IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : ℂ) (Real.exp t))
    (closedComplexAnnulus_isClosed s t)
    (closedComplexAnnulus_subset_closedDisk s t)

/-- The actual real-Cartesian annulus is exactly the inverse image of
this complex annulus under the established real-linear coordinate map. -/
theorem roundAnnulus_eq_complex_preimage (s t : ℝ) :
    roundAnnulus s t =
      complexCoordinate ⁻¹' closedComplexAnnulus s t := by
  ext p
  simp only [roundAnnulus, closedComplexAnnulus, mem_setOf_eq,
    mem_preimage, norm_complexCoordinate]

/-- Exact equality of Lebesgue integrals on the actual complex annulus
and the actual Cartesian annulus. No conformal Jacobian is missing:
the map is the original real-linear isometry ℝ×ℝ ≃ ℂ. -/
theorem integral_complex_closedAnnulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) (s t : ℝ) :
    (∫ z in closedComplexAnnulus s t, F z) =
      ∫ p in roundAnnulus s t, F (complexCoordinate p) := by
  rw [roundAnnulus_eq_complex_preimage]
  exact (Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding F _).symm

/-- Closed inner annuli are contained in a larger OPEN annulus whenever
the logarithmic radial bounds are strict. This is a literal subset
statement in the original complex coordinate geometry. -/
theorem closedComplexAnnulus_subset_openAnnulus
    (s₀ s t t₀ : ℝ) (hleft : s₀ < s) (hright : t < t₀) :
    closedComplexAnnulus s t ⊆
      {z : ℂ | Real.exp s₀ < ‖z‖ ∧ ‖z‖ < Real.exp t₀} := by
  intro z hz
  exact ⟨(Real.exp_lt_exp.mpr hleft).trans_le hz.1,
    hz.2.trans_lt (Real.exp_lt_exp.mpr hright)⟩

end ArithCoh.Archimedean.WentworthCollar
end
