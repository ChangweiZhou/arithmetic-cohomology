module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCoefficients
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The genuine cylinder point vectors represent the SAME original heat -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderL2_coeFn_sum (s : Finset ℤ) (f : ℤ → CylinderL2) :
    ((∑ n ∈ s, f n : CylinderL2) : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => ∑ n ∈ s, f n p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.eq_zero_iff_ae_eq_zero).mp rfl
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    filter_upwards [Lp.coeFn_add (f n) (∑ j ∈ s,f j),ih] with p hp hq
    change (f n + ∑ j ∈ s,f j) p = _
    rw [hp,Pi.add_apply,hq,Finset.sum_insert hn]

/-- Native cylinder heat, represented by its ACTUAL square-summable point
vectors. Strong original Fourier reconstruction and an actual a.e. subsequence
prove the identification, rather than assuming point evaluation of L2. -/
theorem cylinderHeatPointRiesz_original_heat (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    (cylinderHeatPositiveTime ℓ hℓ t u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => inner ℂ (cylinderHeatPointRiesz ℓ hℓ ht p) u := by
  classical
  let F : ℤ → CylinderL2 := fun n => cylinderModeEmbedding n
    (radialModeHeat ℓ hℓ n t (cylinderCoefficientL2 n u))
  let f : ℤ → CylinderCoordinates → ℂ := fun n p => cylinderModeWeight n p *
    radialModeHeatBounded ℓ hℓ n ht (cylinderCoefficientL2 n u) p.1
  have hLp : HasSum F (cylinderHeatPositiveTime ℓ hℓ t u) := by
    simpa only [cylinderHeat_coefficient ℓ hℓ ht] using
      cylinder_fourier_hasSum (cylinderHeatPositiveTime ℓ hℓ t u)
  have hmode : ∀ᵐ p ∂cylinderMeasure, ∀ n : ℤ, F n p = f n p := by
    apply ae_all_iff.mpr
    intro n
    have hr := cylinderFst_measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (radialModeHeatBounded_ae ℓ hℓ n ht (cylinderCoefficientL2 n u))
    filter_upwards [coeFn_cylinderModeEmbedding n
      (radialModeHeat ℓ hℓ n t (cylinderCoefficientL2 n u)),hr] with p hp hq
    change F n p = f n p
    change radialModeHeatBounded ℓ hℓ n ht (cylinderCoefficientL2 n u) p.1 =
      radialModeHeat ℓ hℓ n t (cylinderCoefficientL2 n u) p.1 at hq
    dsimp only [F,f]
    rw [hp,hq]
  have hsum : ∀ᵐ p ∂cylinderMeasure, ∀ s : Finset ℤ,
      (∑ n ∈ s,F n : CylinderL2) p = ∑ n ∈ s,f n p := by
    apply ae_all_iff.mpr
    intro s
    filter_upwards [cylinderL2_coeFn_sum s F,hmode] with p hp hq
    rw [hp]
    exact Finset.sum_congr rfl (fun n _ => hq n)
  have hT : Tendsto (fun s : Finset ℤ => ∑ n ∈ s,F n) atTop
      (𝓝 (cylinderHeatPositiveTime ℓ hℓ t u)) := hLp
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae'
  filter_upwards [ha,hsum] with p hp hq
  have hpoint : Tendsto (fun s : Finset ℤ => ∑ n ∈ s,f n p) atTop
      (𝓝 (inner ℂ (cylinderHeatPointRiesz ℓ hℓ ht p) u)) :=
    cylinderHeatPointRiesz_inner_hasSum ℓ hℓ ht p u
  have hp' : Tendsto (fun j => ∑ n ∈ ns j,f n p) atTop
      (𝓝 ((cylinderHeatPositiveTime ℓ hℓ t u : CylinderCoordinates → ℂ) p)) := by
    simpa only [hq] using hp
  exact tendsto_nhds_unique hp' (hpoint.comp hns)

end ArithCoh.Jorgenson.Degeneration.Spin
