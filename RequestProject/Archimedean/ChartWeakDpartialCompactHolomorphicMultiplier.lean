module

public import RequestProject.Archimedean.ChartDpartialWeakCore
public import RequestProject.Archimedean.ChartWeakDbarMultiplier
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-!
# Compactly supported weak partial commutes with conjugate holomorphic multiplication

A genuine smooth cutoff extends the holomorphic coefficient from a neighborhood
of the compact carrier. Testing against the literal product and using the
existing dbar product rule cancels its derivative on that carrier. Both L2
outputs are the actual bounded compact multipliers; no weak PDE is supplied
as additional operator data.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

/-- The extension agrees with the holomorphic coefficient to first order
on the entire compact carrier, including its boundary. -/
theorem exists_chartCompactHolomorphicExtension {Ω : Opens ℂ} {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ Ω) {c : ℂ → ℂ} (hc : AnalyticOnNhd ℂ c Ω) :
    ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      ∀ z ∈ S, m z = c z ∧ localDbar m z = 0 := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  let m : ℂ → ℂ := fun z => (ψ z : ℂ) * c z
  have hcs : ContDiffOn ℝ ∞ c Ω :=
    (hc.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hm : ContDiff ℝ ∞ m := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (Complex.ofRealCLM.contDiff.comp ψ.contDiff).contDiffAt.mul
        (hcs.contDiffAt (Ω.isOpen.mem_nhds (ψ.tsupport_subset hz)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change ψ w = 0 at hw
        simp only [m, hw, Complex.ofReal_zero, zero_mul])
  have hmc : HasCompactSupport m :=
    (ψ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  refine ⟨m, hm, hmc, ?_⟩
  intro z hz
  have heq : m =ᶠ[𝓝 z] c :=
    ((chartCompactTargetCutoff_eq_one_nhds Ω S hS hsub).filter_mono
      (nhds_le_nhdsSet hz)).mono (fun w hw => by
        change ψ w = 1 at hw
        simp only [m, hw, Complex.ofReal_one, one_mul])
  refine ⟨heq.eq_of_nhds, ?_⟩
  have hzero := localDbar_of_hasDerivAt (hc z (hsub hz)).differentiableAt.hasDerivAt
  unfold localDbar at hzero ⊢
  rw [heq.fderiv_eq]
  exact hzero

/-- The actual weak partial equation is preserved by conjugate holomorphic
multiplication on the original common compact support. The Wirtinger factor
is exactly the one in the existing chart operators. -/
theorem ChartHasWeakDpartial.compact_conjugate_holomorphic
    {Ω : Opens ℂ} {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω)
    {c : ℂ → ℂ} (hc : AnalyticOnNhd ℂ c Ω)
    {u v : ChartL2} (h : ChartHasWeakDpartial u v)
    (hu : ∀ᵐ z ∂volume, z ∉ S → u z = 0)
    (hv : ∀ᵐ z ∂volume, z ∉ S → v z = 0) :
    ChartHasWeakDpartial
      (chartL2CompactMultiplier S hS (fun z => star (c z))
        (hc.continuousOn.mono hsub).star u)
      (chartL2CompactMultiplier S hS (fun z => star (c z))
        (hc.continuousOn.mono hsub).star v) := by
  obtain ⟨m, hm, _, he⟩ := exists_chartCompactHolomorphicExtension hS hsub hc
  let M := chartL2CompactMultiplier S hS (fun z => star (c z))
    (hc.continuousOn.mono hsub).star
  have hmul (q : ChartL2) (hq : ∀ᵐ z ∂volume, z ∉ S → q z = 0) :
      M q =ᵐ[volume] fun z => star (m z) * q z := by
    filter_upwards [coeFn_chartL2CompactMultiplier S hS (fun z => star (c z))
      (hc.continuousOn.mono hsub).star q, hq] with z hM hs
    change M q z = _
    dsimp only [M]
    rw [hM]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, (he z hz).1]
    · rw [indicator_of_notMem hz, hs hz, zero_mul, mul_zero]
  change ChartHasWeakDpartial (M u) (M v)
  intro t
  let mt := chartSmoothMulTest m hm t
  have hleft : inner ℂ (M v) (chartTestL2 t) = inner ℂ v (chartTestL2 mt) := by
    rw [chartL2_inner_test, chartL2_inner_test]
    apply integral_congr_ae
    filter_upwards [hmul v hv] with z hz
    change star (M v z) * t z = star (v z) * (m z * t z)
    rw [hz, star_mul, star_star]
    ring
  have hright : inner ℂ u (chartTestL2 (-(chartDbar ⊤ mt))) =
      inner ℂ (M u) (chartTestL2 (-(chartDbar ⊤ t))) := by
    rw [chartL2_inner_test, chartL2_inner_test]
    apply integral_congr_ae
    filter_upwards [hmul u hu, hu] with z hw hs
    change star (u z) * (-localDbar (fun w => m w * t w) z) =
      star (M u z) * (-localDbar t z)
    rw [hw, star_mul, star_star,
      localDbar_mul (hm.differentiable (by simp) z) (t.contDiff.differentiable (by simp) z)]
    by_cases hz : z ∈ S
    · rw [(he z hz).2, zero_mul, zero_add]
      ring
    · simp only [hs hz, star_zero, zero_mul, mul_zero]
  exact hleft.trans ((h mt).trans hright)

end ArithCoh.Archimedean
