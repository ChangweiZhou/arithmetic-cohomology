module

public import RequestProject.Jorgenson.Degeneration.AnnularClosedDiskDecomposition
public import RequestProject.Jorgenson.Degeneration.PlumbingArbitraryNeckContinuation
public import RequestProject.Jorgenson.Degeneration.FayFixedSeedCoefficients
public import RequestProject.Jorgenson.Degeneration.FayRegularReconstruction

/-! # Every global plumbing form has actual bounded sewing coefficients

Slightly wider contours make both regular parts holomorphic on the closed
unit disks. Their actual Cauchy coefficients therefore inhabit the existing
bounded coefficient Banach space, and their disk series reconstruct the given
neck coefficient. No bounded sequence or sewing representation is assumed.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem fixedSeedCoefficients_reconstruct (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) (i : Fin 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    f i z = coefficientFunction (fixedSeedCoefficients f hf) i z :=
  regularFunction_eq_of_circleCoefficients (f i) (fixedSeedCoefficients f hf) i (hf i)
    (fun n => (fixedSeedCoefficients_apply f hf i n).symm) hz

end ArithCoh.Jorgenson.Degeneration.Fay

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

theorem arbitrary_neck_bounded_decomposition (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    ∃ (a : Fay.CoeffSpace) (c : ℂ), ∀ z ∈ τ.neck,
      coefficient ω (Sum.inr ()) z =
        sewnDifferential τ c (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) z := by
  have hU := (τ.neck.isOpen.union (exteriorCoordinateTarget_isOpen B S e₁)).union
    (reflectedCoordinateDomain_isOpen τ (exteriorCoordinateTarget_isOpen B S e₂))
  obtain ⟨a, b, c, ha, hb, heq⟩ := ComplexAnnulus.exists_closed_disk_decomposition τ.nonzero
    (lt_trans τ.small (by norm_num : (1 / 16 : ℝ) < 1)) hU
    (closed_neck_coordinate_cover B τ S e₁ e₂ he₁ he₂)
    (continuedNeckCoefficient_holomorphic B τ S hcharts hfirst hsecond ω e₁ e₂ he₁ he₂)
  let f : Fin 2 → ℂ → ℂ := fun i => if i = 0 then a else b
  have hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1) := by
    intro i
    by_cases hi : i = 0
    · simpa only [f, if_pos hi] using ha
    · simpa only [f, if_neg hi] using hb
  let A := Fay.fixedSeedCoefficients f hf
  refine ⟨A, c, ?_⟩
  intro z hz
  have haeq : a z = Fay.coefficientFunction A 0 z := by
    simpa only [f, if_pos rfl] using Fay.fixedSeedCoefficients_reconstruct f hf 0 hz.2
  have hbeq : b (τ.value / z) = Fay.coefficientFunction A 1 (τ.value / z) := by
    simpa only [f, if_neg (by decide : (1 : Fin 2) ≠ 0)] using
      Fay.fixedSeedCoefficients_reconstruct f hf 1 (neckSwap_mem τ hz).2
  have h := heq z (ComplexAnnulus.mem_openAnnulus.mpr hz)
  rw [continuedNeckCoefficient_eq B τ S hcharts hfirst hsecond ω e₁ e₂ hz, haeq, hbeq] at h
  exact h

end ArithCoh.Jorgenson.Degeneration.Plumbing
