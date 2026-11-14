module

public import RequestProject.Theta.SpinRefine.DiscRefinement
public import RequestProject.Theta.Surface.HarmonicConstant
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Item 3(c): independence of the spin witness

* `spinLiftPeriodic_scale_iff`: multiplying the witness by a nonzero constant `λ` does not change
  periodicity of the square-root lift (`u ↦ u/μ`, `μ² = λ`); so neither does `spinQuadraticOf`
  (`spinQuadraticOf_scale`). No connectedness is needed for this.
* `exists_const_ratio`: on a compact **connected** `M`, two spin witnesses of the same cocycle
  differ by a nonzero constant: `h'/h` is holomorphic in every chart with transition `1`, so its
  real and imaginary parts are chart-harmonic, hence constant (`chartHarmonic_const`).
* **`spinQuadratic_eq_spinQuadraticOf`**: `spinQuadratic S c hc` (the `Classical.choose`
  witness) equals `spinQuadraticOf S c h` for **every** witness `h`; hence the characteristic is
  witness independent (`isSpinCharacteristic_iff_of_witness`).

The metric `(|h|²/A)^{1/2}` itself scales by `|λ|`; what is invariant is the spectrum data of
`D*D` up to that constant: see `GaugeEnergy.metricScaleEnergyEquiv` (item 2 modules).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ComplexOrder
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} (c : LineCocycle S)

theorem curve_mem_target (γ : ImmersedLoop S) (k : Fin (γ.len + 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ.chain.curve k t ∈ (S.chart (γ.chain.index k)).target :=
  γ.chain.mem k (by rwa [uIcc_of_le zero_le_one])

/-- One direction of the scaling: `h₁ = μ² h₂` on the targets. -/
theorem spinLift_scale {h₁ h₂ : S.ι → ℂ → ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (hh : ∀ i z, z ∈ (S.chart i).target → h₁ i z = μ ^ 2 * h₂ i z) (γ : ImmersedLoop S)
    (hp : SpinLiftPeriodic S c h₂ γ) : SpinLiftPeriodic S c h₁ γ := by
  obtain ⟨u, hc, hpos, hj, hs⟩ := hp
  refine ⟨fun k t => u k t / μ, fun k => (hc k).div_const μ, fun k t ht => ?_, fun k => ?_, ?_⟩
  · rw [hh _ _ (curve_mem_target γ k ht)]
    convert hpos k t ht using 1
    field_simp
  · simp only; rw [hj k]; ring
  · simp only; rw [hs]; ring

/-- **Constant rescaling of the witness.** -/
theorem spinLiftPeriodic_scale_iff {h h' : S.ι → ℂ → ℂ} {l : ℂ} (hl : l ≠ 0)
    (hh : ∀ i z, z ∈ (S.chart i).target → h' i z = l * h i z) (γ : ImmersedLoop S) :
    SpinLiftPeriodic S c h' γ ↔ SpinLiftPeriodic S c h γ := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq l two_pos
  have hμ0 : μ ≠ 0 := by rintro rfl; exact hl (by rw [← hμ]; ring)
  refine ⟨spinLift_scale c (inv_ne_zero hμ0) (fun i z hz => ?_) γ,
    spinLift_scale c hμ0 (fun i z hz => by rw [hh i z hz, hμ]) γ⟩
  rw [hh i z hz, ← hμ, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hμ0), one_mul]

theorem spinQuadraticOf_scale {h h' : S.ι → ℂ → ℂ} {l : ℂ} (hl : l ≠ 0)
    (hh : ∀ i z, z ∈ (S.chart i).target → h' i z = l * h i z) (γ : ImmersedLoop S) :
    spinQuadraticOf S c h' γ = spinQuadraticOf S c h γ := by
  unfold spinQuadraticOf
  by_cases hp : SpinLiftPeriodic S c h γ
  · rw [if_pos hp, if_pos ((spinLiftPeriodic_scale_iff c hl hh γ).mpr hp)]
  · rw [if_neg hp, if_neg (mt (spinLiftPeriodic_scale_iff c hl hh γ).mp hp)]

/-! ### Two witnesses differ by a constant -/

variable {c} {h h' : S.ι → ℂ → ℂ} (hw : IsSpinWitness S c h) (hw' : IsSpinWitness S c h')

include hw hw' in
theorem ratio_transition {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    h' i z / h i z = h' j (transition S.chart i j z) / h j (transition S.chart i j z) := by
  have hzi : z ∈ (S.chart i).target := hz.1
  have hTz : transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hz.2
  have hc : c.coeff i j z ≠ 0 := fun h0 => by
    have := c.coeff_comp i j i z hz ((S.chart i).map_target hzi)
    rw [c.coeff_self i z hzi, h0, zero_mul] at this
    exact zero_ne_one this
  have e1 := hw.2 i j z hz
  have e2 := hw'.2 i j z hz
  set K := (canonicalCocycle S).coeff i j z
  have hK : K ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e1
    exact mul_ne_zero ((hw.1 i).2 z hzi) (pow_ne_zero 2 hc) e1
  have hi := (hw.1 i).2 z hzi
  have hj := (hw.1 j).2 _ hTz
  rw [div_eq_div_iff hi hj]
  have : (h' i z * h j (transition S.chart i j z) - h' j (transition S.chart i j z) * h i z) *
      (K * c.coeff i j z ^ 2) = 0 := by linear_combination (K * h j (transition S.chart i j z)) * e2 -
        (K * h' j (transition S.chart i j z)) * e1
  rcases mul_eq_zero.mp this with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 (mul_ne_zero hK (pow_ne_zero 2 hc))

/-- The global ratio `h'/h` on `M`. -/
def ratioFun (h h' : S.ι → ℂ → ℂ) (p : M) : ℂ :=
  h' (S.cover p).choose (S.chart (S.cover p).choose p) / h (S.cover p).choose (S.chart (S.cover p).choose p)

include hw hw' in
theorem ratioFun_eq {i : S.ι} {p : M} (hp : p ∈ (S.chart i).source) :
    ratioFun h h' p = h' i (S.chart i p) / h i (S.chart i p) := by
  have hq := (S.cover p).choose_spec
  have hz : S.chart (S.cover p).choose p ∈ (transition S.chart (S.cover p).choose i).source :=
    ⟨(S.chart _).map_source hq, by
      change (S.chart (S.cover p).choose).symm (S.chart (S.cover p).choose p) ∈ (S.chart i).source
      rw [(S.chart _).left_inv hq]; exact hp⟩
  have hT : transition S.chart (S.cover p).choose i (S.chart (S.cover p).choose p) = S.chart i p := by
    change S.chart i ((S.chart _).symm (S.chart _ p)) = _; rw [(S.chart _).left_inv hq]
  unfold ratioFun
  rw [ratio_transition hw hw' hz, hT]

include hw hw' in
theorem ratioFun_symm {i : S.ι} {w : ℂ} (hw0 : w ∈ (S.chart i).target) :
    ratioFun h h' ((S.chart i).symm w) = h' i w / h i w := by
  rw [ratioFun_eq hw hw' ((S.chart i).map_target hw0), (S.chart i).right_inv hw0]

include hw hw' in
theorem analyticAt_ratio {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    AnalyticAt ℂ (fun w => h' i w / h i w) z :=
  (((hw'.1 i).1.div (hw.1 i).1 (hw.1 i).2).analyticAt ((S.chart i).open_target.mem_nhds hz))

include hw hw' in
theorem chartHarmonic_ratio (part : ℂ →L[ℝ] ℝ) :
    ChartHarmonic (S := S) (fun p => part (ratioFun h h' p)) := by
  intro i z hz
  have he : (fun p => part (ratioFun h h' p)) ∘ (S.chart i).symm =ᶠ[𝓝 z]
      fun w => part (h' i w / h i w) := by
    filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw0
    simp only [Function.comp, ratioFun_symm hw hw' hw0]
  rw [InnerProductSpace.harmonicAt_congr_nhds he]
  exact (analyticAt_ratio hw hw' hz).harmonicAt.comp_CLM part

include hw hw' in
/-- **Two spin witnesses differ by a nonzero constant** (compact connected `M`). -/
theorem exists_const_ratio [CompactSpace M] [ConnectedSpace M] :
    ∃ l : ℂ, l ≠ 0 ∧ ∀ i z, z ∈ (S.chart i).target → h' i z = l * h i z := by
  obtain ⟨a, ha⟩ := chartHarmonic_const (chartHarmonic_ratio hw hw' Complex.reCLM)
  obtain ⟨b, hb⟩ := chartHarmonic_const (chartHarmonic_ratio hw hw' Complex.imCLM)
  have hconst : ∀ p, ratioFun h h' p = ⟨a, b⟩ := fun p => Complex.ext (ha p) (hb p)
  have key : ∀ i z, z ∈ (S.chart i).target → h' i z = ⟨a, b⟩ * h i z := fun i z hz => by
    rw [← hconst ((S.chart i).symm z), ratioFun_symm hw hw' hz,
      div_mul_cancel₀ _ ((hw.1 i).2 z hz)]
  refine ⟨⟨a, b⟩, fun h0 => ?_, key⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨i, hp⟩ := S.cover p
  have hz := (S.chart i).map_source hp
  exact (hw'.1 i).2 _ hz (by rw [key i _ hz, h0, zero_mul])

include hw in
/-- **3(c): `spinQuadratic` does not depend on the `Classical.choose` witness.** -/
theorem spinQuadratic_eq_spinQuadraticOf [CompactSpace M] [ConnectedSpace M]
    (hc : SpinData S c) (γ : ImmersedLoop S) :
    spinQuadratic S c hc γ = spinQuadraticOf S c h γ := by
  obtain ⟨l, hl, hh⟩ := exists_const_ratio hw hc.choose_spec
  exact spinQuadraticOf_scale c hl hh γ

include hw in
theorem isSpinCharacteristic_iff_of_witness [CompactSpace M] [ConnectedSpace M] {κ : Type}
    [Fintype κ] (m : SymplecticMarking S κ) (hc : SpinData S c) (ε : HalfChar κ) :
    IsSpinCharacteristic S m c hc ε ↔
      ε = (fun i => spinQuadraticOf S c h (m.a i).toImmersedLoop,
        fun i => spinQuadraticOf S c h (m.b i).toImmersedLoop) := by
  unfold IsSpinCharacteristic
  simp only [spinQuadratic_eq_spinQuadraticOf hw hc]

end ArithCoh.Theta.SpinRefine
