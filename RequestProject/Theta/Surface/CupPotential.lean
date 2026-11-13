module

public import RequestProject.Theta.Surface.CupTorusPrimitive
public import RequestProject.Theta.Surface.LoopAreaAnalytic
public import RequestProject.Theta.Surface.MarkingExistenceLattice

/-!
# L3′ step 1: chain potentials modulo `ℤ` of forms with integral periods

* `rePotential_eq_mod`, `rePotential_local_mod`: the real chain potential `rePotential f p₀` of a
  holomorphic form whose loop periods have integral real parts is well defined modulo `ℤ`, and on
  a chart disc it is `Re` of a holomorphic primitive up to integers.
* **`exists_modPotential`**: under the Hodge input, every closed `C^∞` form `β` with integral loop
  periods has a potential modulo `ℤ` (`ModPotential β`): with `β = Re (f dz) + dφ`,
  `Φ = rePotential f p₀ + φ`, locally `Re G + φ` for a holomorphic primitive `G` of `f`.
* `dualForm_modPotential`: the dual character forms of a ℤ-basis of `Λ` have such potentials.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M} [PreconnectedSpace M]

theorem rePotential_eq_mod (f : holForms S)
    (hf : ∀ γ : ChartLoop S, ∃ n : ℤ, (chainIntegral S γ f).re = n)
    (p₀ : M) {n : ℕ} (C : ChartChain S n) (hs : C.start = p₀) :
    ∃ m : ℤ, rePotential f p₀ C.finish = (chartChainIntegral S C f).re + m := by
  obtain ⟨hs', hf'⟩ := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose_spec
  set C₀ := (exists_chartChain (S := S) p₀ C.finish).choose_spec.choose
  obtain ⟨k, L, hLs, hLf, hL⟩ := exists_chain_sub _ C C₀ hf'
  obtain ⟨m, hm⟩ := hf ⟨k, L, hLf.trans (hs.trans (hs'.symm.trans hLs.symm))⟩
  rw [chainIntegral_apply] at hm
  change (L.integral (holFormToDifferential S f)).re = m at hm
  rw [hL, Complex.sub_re] at hm
  refine ⟨m, ?_⟩
  change (C₀.integral (holFormToDifferential S f)).re =
    (C.integral (holFormToDifferential S f)).re + m
  linarith

theorem rePotential_local_mod (f : holForms S)
    (hf : ∀ γ : ChartLoop S, ∃ n : ℤ, (chainIntegral S γ f).re = n)
    (p₀ : M) (i : S.ι) {q : M} (hq : q ∈ (S.chart i).source) {r : ℝ}
    (hball : ball (S.chart i q) r ⊆ (S.chart i).target) {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (S.chart i q) r, HasDerivAt F (f.1 i z) z) {z' : ℂ}
    (hz' : z' ∈ ball (S.chart i q) r) :
    ∃ m : ℤ, rePotential f p₀ ((S.chart i).symm z') =
      rePotential f p₀ q + (F z' - F (S.chart i q)).re + m := by
  obtain ⟨n, C, hs, hfin⟩ := exists_chartChain (S := S) p₀ q
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz'
  have hc : S.chart i q ∈ ball (S.chart i q) r := mem_ball_self hr
  have hmem := segCurve_mem_ball hc hz'
  have hjoin : C.finish = (S.chart i).symm (segCurve (S.chart i q) z' 0) := by
    simp [segCurve, hfin, (S.chart i).left_inv hq]
  set C' := C.appendSegment i (segCurve (S.chart i q) z') (contDiff_segCurve _ _)
    (hmem.mono_right hball) hjoin
  have hC'fin : C'.finish = (S.chart i).symm z' := by simp [C', segCurve]
  have hC's : C'.start = p₀ := by simp [C', hs]
  obtain ⟨m₁, hq'⟩ := rePotential_eq_mod f hf p₀ C hs
  rw [hfin] at hq'
  obtain ⟨m₂, h2⟩ := rePotential_eq_mod f hf p₀ C' hC's
  rw [hC'fin] at h2
  refine ⟨m₂ - m₁, ?_⟩
  rw [h2, hq']
  change (C'.integral (holFormToDifferential S f)).re + m₂ =
    (C.integral (holFormToDifferential S f)).re + m₁ + _ + ((m₂ - m₁ : ℤ) : ℝ)
  simp only [C', ChartChain.appendSegment_integral]
  have hseg := integral_segCurve_primitive (E := ℂ) (g := fun z => f.1 i z) (G := F) hF
    ((f.2.1 i).continuousOn.mono hball) hc hz'
  rw [period]
  simp only [coefficient_holFormToDifferential]
  rw [hseg, Complex.add_re]
  push_cast
  ring

theorem hasFDerivAt_re_of_hasDerivAt {F : ℂ → ℂ} {c w : ℂ} (h : HasDerivAt F c w) :
    HasFDerivAt (fun z => (F z).re) (reMulCLM c) w := by
  have h1 := reCLM.hasFDerivAt.comp w (h.hasFDerivAt.restrictScalars ℝ)
  convert h1 using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

/-- **Step 1**: a closed form with integral loop periods has a potential modulo `ℤ`. -/
theorem exists_modPotential [Nonempty M] (hH : HodgeDecompositionExistsSmooth S)
    (β : SmoothRealForm S) (hβ : β.IsClosedForm)
    (hint : ∀ γ : ChartLoop S, ∃ n : ℤ, β.chainPeriod γ.chain = n) :
    Nonempty (ModPotential β) := by
  obtain ⟨f, φ, hφ⟩ := hH β hβ
  have hf : ∀ γ : ChartLoop S, ∃ n : ℤ, (chainIntegral S γ f).re = n := fun γ => by
    obtain ⟨n, hn⟩ := hint γ
    refine ⟨n, ?_⟩
    rw [← hn]
    exact (sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero β.coeff
      (fun i => (β.smooth i).continuousOn) f φ hφ γ)).symm
  set p₀ := Classical.arbitrary M
  refine ⟨⟨fun p => rePotential f p₀ p + φ p, fun i z hz => ?_⟩⟩
  have hq : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
  obtain ⟨r, hr, F, hball, hF⟩ := exists_local_primitive f i hq
  rw [hcz] at hball hF
  refine ⟨r, hr, fun w => rePotential f p₀ ((S.chart i).symm z) + (F w - F z).re +
    φ ((S.chart i).symm w), hball, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : HasFDerivAt (fun w => (F w).re) (reMulCLM (f.1 i w)) w :=
      hasFDerivAt_re_of_hasDerivAt (hF w hw)
    have h2 := hφ i w (hball hw)
    have h3 := ((h1.sub_const (F z).re).const_add (rePotential f p₀ ((S.chart i).symm z))).add h2
    convert h3 using 1
    · abel
  · have hw' : w ∈ ball (S.chart i ((S.chart i).symm z)) r := by rwa [hcz]
    have hball' : ball (S.chart i ((S.chart i).symm z)) r ⊆ (S.chart i).target := by rwa [hcz]
    have hF' : ∀ z' ∈ ball (S.chart i ((S.chart i).symm z)) r, HasDerivAt F (f.1 i z') z' := by
      rwa [hcz]
    obtain ⟨m, hm⟩ := rePotential_local_mod f hf p₀ i hq hball' hF' hw'
    refine ⟨m, ?_⟩
    simp only
    rw [hm, hcz]
    ring

section Cup

variable [CompactSpace M] [T2Space M] [Nonempty M]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ (loopPeriods S))

theorem dualForm_chainPeriod_int (r : Fin n) (γ : ChartLoop S) :
    ∃ m : ℤ, (dualForm b r).chainPeriod γ.chain = m :=
  ⟨_, dualForm_chainPeriod b r γ⟩

/-- The dual character forms have potentials modulo `ℤ`. -/
theorem dualForm_modPotential (hH : HodgeDecompositionExistsSmooth S) (r : Fin n) :
    Nonempty (ModPotential (dualForm b r)) :=
  exists_modPotential hH _ (dualForm_isClosedForm b r) (dualForm_chainPeriod_int b r)

end Cup

end ArithCoh.Theta
