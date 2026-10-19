import RequestProject.Archimedean.ChartCompactTargetCutoff
import RequestProject.Archimedean.ChartWirtinger

/-!
# The constructed moving-divisor cutoff and its annular derivative support

The cutoff is a genuine chart test function on the radius `r` disk. It equals
one on a neighborhood of the closed half-radius disk. Consequently the
compact topological support of its actual Wirtinger derivative lies in the
strict annulus `r / 2 < ‖z‖ < r`.
-/

noncomputable section

open Set Filter TopologicalSpace Metric
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

/-- The open coordinate disk supporting the moving-divisor cutoff. -/
def movingDivisorCutoffOpen (r : ℝ) : Opens ℂ :=
  ⟨ball 0 r, isOpen_ball⟩

@[simp] theorem mem_movingDivisorCutoffOpen (r : ℝ) (z : ℂ) :
    z ∈ movingDivisorCutoffOpen r ↔ ‖z‖ < r := by
  simp [movingDivisorCutoffOpen, mem_ball, dist_zero_right]

theorem movingDivisorCutoff_half_closedBall_subset (r : ℝ) (hr : 0 < r) :
    closedBall (0 : ℂ) (r / 2) ⊆ movingDivisorCutoffOpen r := by
  intro z hz
  have hz' : ‖z‖ ≤ r / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hz
  exact (mem_movingDivisorCutoffOpen r z).mpr (hz'.trans_lt (half_lt_self hr))

/-- A constructed real cutoff, without an externally supplied cutoff witness. -/
def movingDivisorCutoffReal (r : ℝ) (hr : 0 < r) :
    𝓓(movingDivisorCutoffOpen r, ℝ) :=
  chartCompactTargetCutoff (movingDivisorCutoffOpen r) (closedBall 0 (r / 2))
    (isCompact_closedBall 0 (r / 2))
    (movingDivisorCutoff_half_closedBall_subset r hr)

/-- The same cutoff as a complex test function, by actual linear postcomposition. -/
def movingDivisorCutoff (r : ℝ) (hr : 0 < r) :
    𝓓(movingDivisorCutoffOpen r, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM (movingDivisorCutoffReal r hr)

@[simp] theorem movingDivisorCutoff_apply (r : ℝ) (hr : 0 < r) (z : ℂ) :
    movingDivisorCutoff r hr z = (movingDivisorCutoffReal r hr z : ℂ) := rfl

theorem movingDivisorCutoffReal_contDiff (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (movingDivisorCutoffReal r hr) :=
  (movingDivisorCutoffReal r hr).contDiff

theorem movingDivisorCutoff_contDiff (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (movingDivisorCutoff r hr) :=
  (movingDivisorCutoff r hr).contDiff

theorem movingDivisorCutoffReal_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (movingDivisorCutoffReal r hr) :=
  (movingDivisorCutoffReal r hr).hasCompactSupport

theorem movingDivisorCutoff_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (movingDivisorCutoff r hr) :=
  (movingDivisorCutoff r hr).hasCompactSupport

theorem movingDivisorCutoffReal_mem_Icc (r : ℝ) (hr : 0 < r) (z : ℂ) :
    movingDivisorCutoffReal r hr z ∈ Icc (0 : ℝ) 1 :=
  chartCompactTargetCutoff_mem_Icc _ _ _ _ z

theorem movingDivisorCutoff_norm_le (r : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖movingDivisorCutoff r hr z‖ ≤ 1 := by
  rw [movingDivisorCutoff_apply, Complex.norm_real]
  exact chartCompactTargetCutoff_norm_le _ _ _ _ z

theorem movingDivisorCutoff_tsupport_subset (r : ℝ) (hr : 0 < r) :
    tsupport (movingDivisorCutoff r hr) ⊆ ball (0 : ℂ) r :=
  (movingDivisorCutoff r hr).tsupport_subset

/-- The plateau is a neighborhood of the closed disk, including its boundary. -/
theorem movingDivisorCutoffReal_eq_one_nhds (r : ℝ) (hr : 0 < r) :
    ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) (r / 2)),
      movingDivisorCutoffReal r hr z = 1 :=
  chartCompactTargetCutoff_eq_one_nhds _ _ _ _

theorem movingDivisorCutoff_eq_one_nhds (r : ℝ) (hr : 0 < r) :
    ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) (r / 2)),
      movingDivisorCutoff r hr z = 1 := by
  exact (movingDivisorCutoffReal_eq_one_nhds r hr).mono fun z hz => by
    simp only [movingDivisorCutoff_apply, hz, Complex.ofReal_one]

theorem movingDivisorCutoff_eq_one_of_norm_le (r : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) : movingDivisorCutoff r hr z = 1 :=
  (movingDivisorCutoff_eq_one_nhds r hr).self_of_nhdsSet z
    (by simpa only [mem_closedBall, dist_zero_right] using hz)

/-- The literal chart Wirtinger derivative of the constructed complex cutoff. -/
def movingDivisorCutoffDbar (r : ℝ) (hr : 0 < r) :
    𝓓(movingDivisorCutoffOpen r, ℂ) :=
  chartDbar (movingDivisorCutoffOpen r) (movingDivisorCutoff r hr)

@[simp] theorem movingDivisorCutoffDbar_apply (r : ℝ) (hr : 0 < r) (z : ℂ) :
    movingDivisorCutoffDbar r hr z = localDbar (movingDivisorCutoff r hr) z := rfl

/-- The support used by integral receivers is the actual derivative's
closed topological support, rather than a separately supplied compact set. -/
def movingDivisorCutoffDbarSupport (r : ℝ) (hr : 0 < r) : Set ℂ :=
  tsupport (movingDivisorCutoffDbar r hr)

theorem movingDivisorCutoffDbar_contDiff (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (movingDivisorCutoffDbar r hr) :=
  (movingDivisorCutoffDbar r hr).contDiff

theorem movingDivisorCutoffDbar_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (movingDivisorCutoffDbar r hr) :=
  (movingDivisorCutoffDbar r hr).hasCompactSupport

theorem movingDivisorCutoffDbarSupport_isCompact (r : ℝ) (hr : 0 < r) :
    IsCompact (movingDivisorCutoffDbarSupport r hr) :=
  (movingDivisorCutoffDbar r hr).hasCompactSupport

theorem movingDivisorCutoffDbarSupport_isClosed (r : ℝ) (hr : 0 < r) :
    IsClosed (movingDivisorCutoffDbarSupport r hr) :=
  isClosed_tsupport _

theorem movingDivisorCutoffDbarSupport_subset_cutoff (r : ℝ) (hr : 0 < r) :
    movingDivisorCutoffDbarSupport r hr ⊆ tsupport (movingDivisorCutoff r hr) :=
  chartDbar_support _ _

/-- Differentiating the neighborhood plateau leaves a neighborhood of zero,
which excludes the boundary of the closed half-radius disk from the support. -/
theorem movingDivisorCutoffDbar_eq_zero_nhds (r : ℝ) (hr : 0 < r) :
    ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) (r / 2)),
      movingDivisorCutoffDbar r hr z = 0 := by
  apply (movingDivisorCutoff_eq_one_nhds r hr).eventually_nhdsSet.mono
  intro z hz
  have he : (movingDivisorCutoff r hr : ℂ → ℂ) =ᶠ[𝓝 z] (fun _ => 1) := hz
  have hderiv : fderiv ℝ (movingDivisorCutoff r hr) z =
      fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z := he.fderiv_eq
  change dbarCoefficient (fderiv ℝ (movingDivisorCutoff r hr) z) = 0
  rw [hderiv, fderiv_const_apply]
  exact map_zero dbarCoefficient

theorem movingDivisorCutoffDbar_eq_zero_of_norm_le (r : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) : movingDivisorCutoffDbar r hr z = 0 :=
  (movingDivisorCutoffDbar_eq_zero_nhds r hr).self_of_nhdsSet z
    (by simpa only [mem_closedBall, dist_zero_right] using hz)

theorem movingDivisorCutoffDbar_notMem_support_of_norm_le
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    z ∉ movingDivisorCutoffDbarSupport r hr := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  exact (movingDivisorCutoffDbar_eq_zero_nhds r hr).filter_mono
    (nhds_le_nhdsSet (by simpa only [mem_closedBall, dist_zero_right] using hz))

/-- Compact support in the strict annulus, for the actual constructed derivative. -/
theorem movingDivisorCutoffDbarSupport_subset_annulus (r : ℝ) (hr : 0 < r) :
    movingDivisorCutoffDbarSupport r hr ⊆ {z : ℂ | r / 2 < ‖z‖ ∧ ‖z‖ < r} := by
  intro z hz
  refine ⟨lt_of_not_ge (fun h =>
    movingDivisorCutoffDbar_notMem_support_of_norm_le r hr h hz), ?_⟩
  exact (mem_movingDivisorCutoffOpen r z).mp
    ((movingDivisorCutoffDbar r hr).tsupport_subset hz)

theorem movingDivisorCutoffDbar_eq_zero_of_notMem_support
    (r : ℝ) (hr : 0 < r) {z : ℂ}
    (hz : z ∉ movingDivisorCutoffDbarSupport r hr) :
    movingDivisorCutoffDbar r hr z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

end ArithCoh.Archimedean.ThetaFamily
