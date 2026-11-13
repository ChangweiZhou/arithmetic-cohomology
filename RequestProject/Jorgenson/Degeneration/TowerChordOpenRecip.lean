module

public import RequestProject.Theta.Surface.ChordOpen
public import RequestProject.Jorgenson.Degeneration.TowerBilinearW
public import RequestProject.Jorgenson.Degeneration.TowerFay2Data

/-!
# Route D §5 (generic): regularized third-kind forms and exact reciprocity

Setting: a compact surface (atlas `S`) with an open chord path `P` from `q₂ = P.src` to
`q₁ = P.tgt` (`ChordPath`), and a **third-kind differential** `T : ThirdKind P`: holomorphic
coefficients `Ω i` off the two ends with the covector law, and the polar parts
`Ω = κ/(z − z₁) + h₁` at `q₁`, `Ω = −κ/(z − z₂) + h₂` at `q₂` (`κ = 1/2πi`, `kap`).

* **Regularization** (§5 step 2): `η = Ω dz − κ dFs/Fs` extends smoothly over the two ends
  (`ηraw`, `η`; the singular parts cancel: `η_local_end`). Its real and imaginary parts are closed
  `C^∞` real forms on the whole surface: **`ThirdKind.ρ`**, **`ThirdKind.ρ₂`**
  (`ρ = Re Ω − J/2π`, `ρ₂ = Im Ω + R/2π`), `ρ_isClosedForm`, `ρ₂_isClosedForm`.
* **Periods** (`chainPeriod_ρ`, `chainPeriod_ρ₂`): on chains avoiding the chord supports they are
  `Re`, `Im` of the `Ω`-period `T.period`.
* **The `∂̄`-pairing** (§5 step 4, `wedge_identity`): pointwise `Ω ∧ g dz = 0` leaves the
  compactly supported `∂̄ log F` term, computed chord by chord (`ChartSeg.thetaS_integral`):
  `∫ ρ ∧ Re g + ∫ ρ₂ ∧ Re (i g) = −Re (pathPeriod P g)`.
* **Exact reciprocity** (§5 step 5, **`period_b_eq_pathPeriod`**): for a symplectic marking whose
  loops avoid the chord supports, with the Hodge input, zero `Ω`-A-periods and an A-normalized
  holomorphic `f` (`A_x f = δ_xj`): `B_j Ω = pathPeriod P f` — exactly, no lattice ambiguity.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerChordOpen

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Archimedean
  ArithCoh.Jorgenson.Degeneration.TowerFay2

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- `κ = 1/2πi`, the residue of the normalized third-kind seed. -/
def kap : ℂ := 1 / (((2 * Real.pi : ℝ) : ℂ) * I)

theorem two_im_kap (c : ℂ) : 2 * (kap * (Real.pi * c)).im = -c.re := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk : kap * (Real.pi : ℂ) = -I / 2 := by
    rw [kap]
    push_cast
    field_simp
    rw [sq, I_mul_I]
    ring
  rw [← mul_assoc, hk]
  simp [Complex.mul_im]
  ring

/-- The holomorphic period of an open chord path (as theta's `chordPeriod`). -/
def pathPeriod (P : ChordPath S) (g : holForms S) : ℂ :=
  ∑ k, ((P.seg k).b - (P.seg k).a) *
    ∫ t in (0 : ℝ)..1, g.1 (P.seg k).i (segPt (P.seg k).a (P.seg k).b t)

theorem pathPeriod_smul (P : ChordPath S) (c : ℂ) (g : holForms S) :
    pathPeriod P (c • g) = c * pathPeriod P g := by
  unfold pathPeriod
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun t => (c • g).1 (P.seg k).i (segPt (P.seg k).a (P.seg k).b t)) =
    fun t => c * g.1 (P.seg k).i (segPt (P.seg k).a (P.seg k).b t) from rfl,
    intervalIntegral.integral_const_mul]
  ring

variable (S) in
/-- **A third-kind differential** with poles at the ends of the open chord path `P`: holomorphic
coefficients with the covector law off the ends, and residue `κ` at `P.tgt`, `−κ` at `P.src`. -/
structure ThirdKind (P : ChordPath S) where
  Ω : S.ι → ℂ → ℂ
  holo : ∀ i w, w ∈ (S.chart i).target → (S.chart i).symm w ∉ P.ends →
    DifferentiableAt ℂ (Ω i) w
  cocycle : ∀ i j w, w ∈ (transition S.chart i j).source → (S.chart i).symm w ∉ P.ends →
    Ω i w = deriv (transition S.chart i j) w * Ω j (transition S.chart i j w)
  e₁ : S.ι
  mem₁ : P.tgt ∈ (S.chart e₁).source
  h₁ : ℂ → ℂ
  h₁_smooth : ContDiffAt ℝ ∞ h₁ (S.chart e₁ P.tgt)
  local₁ : ∀ᶠ z in 𝓝[≠] (S.chart e₁ P.tgt), Ω e₁ z = kap / (z - S.chart e₁ P.tgt) + h₁ z
  e₂ : S.ι
  mem₂ : P.src ∈ (S.chart e₂).source
  h₂ : ℂ → ℂ
  h₂_smooth : ContDiffAt ℝ ∞ h₂ (S.chart e₂ P.src)
  local₂ : ∀ᶠ z in 𝓝[≠] (S.chart e₂ P.src), Ω e₂ z = -kap / (z - S.chart e₂ P.src) + h₂ z

namespace ThirdKind

variable {P : ChordPath S} (T : ThirdKind S P)

/-- `Ω dz − κ dFs/Fs` (off the ends). -/
def ηraw (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℂ := T.Ω i w • (1 : ℂ →L[ℝ] ℂ) - kap • P.Lc i w

open scoped Classical in
/-- **The regularized form** `η = Ω dz − κ dFs/Fs`, extended over the ends by its limits. -/
def η (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  if (S.chart i).symm w ∈ P.ends then limUnder (𝓝[≠] w) (T.ηraw i) else T.ηraw i w

theorem η_of_notMem {i : S.ι} {w : ℂ} (h : (S.chart i).symm w ∉ P.ends) : T.η i w = T.ηraw i w :=
  if_neg h

theorem ηraw_cocycle (i j : S.ι) {w : ℂ} (hw : w ∈ (transition S.chart i j).source)
    (hne : (S.chart i).symm w ∉ P.ends) :
    T.ηraw i w = (T.ηraw j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  rw [ηraw, ηraw, T.cocycle i j w hw hne, P.Lc_cocycle i j hw hne]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

theorem Ω_contDiffAt {i : S.ι} {w : ℂ} (hw : w ∈ P.O i) : ContDiffAt ℝ ∞ (T.Ω i) w := by
  have hd : DifferentiableOn ℂ (T.Ω i) (P.O i) := fun u hu =>
    (T.holo i u hu.1 hu.2).differentiableWithinAt
  exact ((hd.analyticAt ((P.isOpen_O i).mem_nhds hw)).contDiffAt).restrict_scalars ℝ

theorem ηraw_contDiffAt {i : S.ι} {w : ℂ} (hw : w ∈ P.O i) : ContDiffAt ℝ ∞ (T.ηraw i) w :=
  ((T.Ω_contDiffAt hw).smul contDiffAt_const).sub
    (((P.Lc_smooth i).contDiffAt ((P.isOpen_O i).mem_nhds hw)).const_smul kap)

theorem η_eventuallyEq_raw {i : S.ι} {w : ℂ} (hw : w ∈ P.O i) : T.η i =ᶠ[𝓝 w] T.ηraw i := by
  filter_upwards [(P.isOpen_O i).mem_nhds hw] with u hu
  exact T.η_of_notMem hu.2

theorem _root_.ArithCoh.Theta.ChordPath.eventually_symm_notMem_ends (P : ChordPath S) (i : S.ι) {w₀ : ℂ} (hw₀ : w₀ ∈ (S.chart i).target) :
    ∀ᶠ u in 𝓝[≠] w₀, (S.chart i).symm u ∉ P.ends :=
  (P.eventually_symm_notMem_V i hw₀).mono fun _ hu h => hu (P.ends_subset_V h)

theorem _root_.ArithCoh.Theta.ChordPath.eventually_mem_O (P : ChordPath S) (i : S.ι) {w₀ : ℂ} (hw₀ : w₀ ∈ (S.chart i).target) :
    ∀ᶠ u in 𝓝[≠] w₀, u ∈ P.O i := by
  filter_upwards [P.eventually_symm_notMem_ends i hw₀,
    nhdsWithin_le_nhds ((S.chart i).open_target.mem_nhds hw₀)] with u hu hu'
  exact ⟨hu', hu⟩

/-- At an end, `η` equals any continuous local representative of `ηraw`. -/
theorem η_eventuallyEq_of {i : S.ι} {w₀ : ℂ} (hw₀ : w₀ ∈ (S.chart i).target)
    (he : (S.chart i).symm w₀ ∈ P.ends) {ψ : ℂ → ℂ →L[ℝ] ℂ} (hψ : ContinuousAt ψ w₀)
    (hev : T.ηraw i =ᶠ[𝓝[≠] w₀] ψ) : T.η i =ᶠ[𝓝 w₀] ψ := by
  have hlim : limUnder (𝓝[≠] w₀) (T.ηraw i) = ψ w₀ :=
    ((hψ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm).limUnder_eq
  have h0 : T.η i w₀ = ψ w₀ := by rw [η, if_pos he, hlim]
  have hp : ∀ᶠ u in 𝓝[≠] w₀, T.η i u = ψ u := by
    filter_upwards [P.eventually_symm_notMem_ends i hw₀, hev] with u hu hu'
    rw [T.η_of_notMem hu, hu']
  exact (eventually_nhdsWithin_iff.1 hp).mono fun u hu => by
    by_cases h : u = w₀
    · rw [h]; exact h0
    · exact hu h

/-- The local representative at `q₁` in the chart `e₁`. -/
theorem raw_local₁ : ∃ ψ : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ ψ (S.chart T.e₁ P.tgt) ∧
    T.ηraw T.e₁ =ᶠ[𝓝[≠] (S.chart T.e₁ P.tgt)] ψ := by
  obtain ⟨K, hK, hK0, hev⟩ := P.G_local_end T.e₁ T.mem₁
  rw [P.ord_sum_tgt] at hev
  refine ⟨fun z => T.h₁ z • (1 : ℂ →L[ℝ] ℂ) - kap • ((K z)⁻¹ • fderiv ℝ K z), ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ∞ (fun z => (K z)⁻¹ • fderiv ℝ K z) _ :=
      (hK.inv hK0).smul (hK.fderiv_right (m := ∞) (by simp))
    exact (T.h₁_smooth.smul contDiffAt_const).sub (h3.const_smul kap)
  · filter_upwards [T.local₁, P.Lc_local_of hK hK0 hev, self_mem_nhdsWithin] with z hz hL hzz
    have hz0 : z - S.chart T.e₁ P.tgt ≠ 0 := sub_ne_zero.2 hzz
    rw [ηraw, hz, hL]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- The local representative at `q₂` in the chart `e₂`. -/
theorem raw_local₂ : ∃ ψ : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ ψ (S.chart T.e₂ P.src) ∧
    T.ηraw T.e₂ =ᶠ[𝓝[≠] (S.chart T.e₂ P.src)] ψ := by
  obtain ⟨K, hK, hK0, hev⟩ := P.G_local_end T.e₂ T.mem₂
  rw [P.ord_sum_src] at hev
  refine ⟨fun z => T.h₂ z • (1 : ℂ →L[ℝ] ℂ) - kap • ((K z)⁻¹ • fderiv ℝ K z), ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ∞ (fun z => (K z)⁻¹ • fderiv ℝ K z) _ :=
      (hK.inv hK0).smul (hK.fderiv_right (m := ∞) (by simp))
    exact (T.h₂_smooth.smul contDiffAt_const).sub (h3.const_smul kap)
  · filter_upwards [T.local₂, P.Lc_local_of hK hK0 hev, self_mem_nhdsWithin] with z hz hL hzz
    have hz0 : z - S.chart T.e₂ P.src ≠ 0 := sub_ne_zero.2 hzz
    rw [ηraw, hz, hL]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- Transfer of a local representative at an end to any chart. -/
theorem raw_local_transfer {e : S.ι} {q : M} (hq : q ∈ (S.chart e).source)
    {ψ : ℂ → ℂ →L[ℝ] ℂ} (hψ : ContDiffAt ℝ ∞ ψ (S.chart e q))
    (hev : T.ηraw e =ᶠ[𝓝[≠] (S.chart e q)] ψ) (i : S.ι) {w₀ : ℂ}
    (hw₀ : w₀ ∈ (S.chart i).target) (hsq : (S.chart i).symm w₀ = q) :
    ∃ ψ' : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ ψ' w₀ ∧ T.ηraw i =ᶠ[𝓝[≠] w₀] ψ' := by
  set τ := transition S.chart i e
  have hwT : w₀ ∈ τ.source :=
    ⟨hw₀, (show (S.chart i).symm w₀ ∈ (S.chart e).source from hsq ▸ hq)⟩
  have hτw : τ w₀ = S.chart e q := by
    change S.chart e ((S.chart i).symm w₀) = _
    rw [hsq]
  have hτc : ContDiffAt ℝ ∞ τ w₀ := ChartSeg.transition_contDiffAt hwT
  have hdan : AnalyticAt ℂ τ w₀ := (analyticOnNhd_of_mem_complexGroupoid (S.holo i e)) w₀ hwT
  have hdc : ContDiffAt ℝ ∞ (deriv τ) w₀ := (hdan.deriv.contDiffAt).restrict_scalars ℝ
  refine ⟨fun u => (ψ (τ u)).comp ((deriv τ u) • (1 : ℂ →L[ℝ] ℂ)), ?_, ?_⟩
  · have hψ' : ContDiffAt ℝ ∞ ψ (τ w₀) := by rw [hτw]; exact hψ
    exact (hψ'.comp w₀ hτc).clm_comp (hdc.smul contDiffAt_const)
  · have hcont : Tendsto τ (𝓝[≠] w₀) (𝓝[≠] (S.chart e q)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [← hτw]; exact hτc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (τ.open_source.mem_nhds hwT), self_mem_nhdsWithin]
          with u hu hu'
        exact fun h => hu' (τ.injOn hu hwT (h.trans hτw.symm))
    filter_upwards [P.eventually_symm_notMem_ends i hw₀, hcont.eventually hev,
      nhdsWithin_le_nhds (τ.open_source.mem_nhds hwT)] with u hu hψu hτu
    rw [T.ηraw_cocycle i e hτu hu, hψu]

/-- **Removability**: at the ends, `η` is smooth. -/
theorem η_local_end {i : S.ι} {w₀ : ℂ} (hw₀ : w₀ ∈ (S.chart i).target)
    (he : (S.chart i).symm w₀ ∈ P.ends) :
    ∃ ψ : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ ψ w₀ ∧ T.η i =ᶠ[𝓝 w₀] ψ := by
  have key : ∃ ψ' : ℂ → ℂ →L[ℝ] ℂ, ContDiffAt ℝ ∞ ψ' w₀ ∧ T.ηraw i =ᶠ[𝓝[≠] w₀] ψ' := by
    rcases he with h | h
    · obtain ⟨ψ, hψ, hev⟩ := T.raw_local₂
      exact T.raw_local_transfer T.mem₂ hψ hev i hw₀ (mem_singleton_iff.1 h)
    · obtain ⟨ψ, hψ, hev⟩ := T.raw_local₁
      exact T.raw_local_transfer T.mem₁ hψ hev i hw₀ h
  obtain ⟨ψ, hψ, hev⟩ := key
  exact ⟨ψ, hψ, T.η_eventuallyEq_of hw₀ he hψ.continuousAt hev⟩

theorem η_contDiffAt {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target) :
    ContDiffAt ℝ ∞ (T.η i) w := by
  by_cases he : (S.chart i).symm w ∈ P.ends
  · obtain ⟨ψ, hψ, hev⟩ := T.η_local_end hw he
    exact hψ.congr_of_eventuallyEq hev
  · exact (T.ηraw_contDiffAt ⟨hw, he⟩).congr_of_eventuallyEq (T.η_eventuallyEq_raw ⟨hw, he⟩)

theorem η_contDiffOn (i : S.ι) : ContDiffOn ℝ ∞ (T.η i) (S.chart i).target :=
  fun _ hw => (T.η_contDiffAt hw).contDiffWithinAt

theorem η_cocycle (i j : S.ι) {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    T.η i w = (T.η j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  set τ := transition S.chart i j
  have hp : ∀ u ∈ τ.source, (S.chart j).symm (τ u) = (S.chart i).symm u := fun u hu =>
    (S.chart j).left_inv hu.2
  have hoff : ∀ u ∈ τ.source, (S.chart i).symm u ∉ P.ends →
      T.η i u = (T.η j (τ u)).comp ((deriv τ u) • (1 : ℂ →L[ℝ] ℂ)) := by
    intro u hu he
    rw [T.η_of_notMem he, T.η_of_notMem (by rwa [hp u hu]), T.ηraw_cocycle i j hu he]
  by_cases he : (S.chart i).symm w ∈ P.ends
  · have hτz : τ w ∈ (S.chart j).target := (τ.map_source hw).1
    have hdan : AnalyticAt ℂ τ w := (analyticOnNhd_of_mem_complexGroupoid (S.holo i j)) w hw
    have h1 : Tendsto (T.η i) (𝓝[≠] w) (𝓝 (T.η i w)) :=
      (T.η_contDiffAt hw.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc2 : ContinuousAt (fun u => (T.η j (τ u)).comp ((deriv τ u) • (1 : ℂ →L[ℝ] ℂ))) w :=
      ((T.η_contDiffAt hτz).continuousAt.comp
        (ChartSeg.transition_contDiffAt hw).continuousAt).clm_comp
        (hdan.deriv.continuousAt.smul continuousAt_const)
    have h2 := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [P.eventually_symm_notMem_ends i hw.1,
      nhdsWithin_le_nhds (τ.open_source.mem_nhds hw)] with u hu hu'
    exact (hoff u hu' hu).symm
  · exact hoff w hw he

/-- `dη = 0` (complex form). -/
theorem η_fderiv_symm (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) (v w : ℂ) :
    fderiv ℝ (T.η i) z v w = fderiv ℝ (T.η i) z w v := by
  have hoff : ∀ u ∈ P.O i, fderiv ℝ (T.η i) u v w = fderiv ℝ (T.η i) u w v := by
    intro u hu
    rw [(T.η_eventuallyEq_raw hu).fderiv_eq]
    have hΩ : HasFDerivAt (T.Ω i) ((deriv (T.Ω i) u) • (1 : ℂ →L[ℝ] ℂ)) u := by
      have := ((T.holo i u hu.1 hu.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      convert this using 1
      ext1 x
      simp [mul_comm]
    have hL : DifferentiableAt ℝ (P.Lc i) u :=
      ((P.Lc_smooth i).contDiffAt ((P.isOpen_O i).mem_nhds hu)).differentiableAt (by simp)
    have hd : HasFDerivAt (T.ηraw i)
        (((deriv (T.Ω i) u) • (1 : ℂ →L[ℝ] ℂ)).smulRight (1 : ℂ →L[ℝ] ℂ) -
          kap • fderiv ℝ (P.Lc i) u) u :=
      (hΩ.smul_const (1 : ℂ →L[ℝ] ℂ)).sub (hL.hasFDerivAt.const_smul kap)
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    rw [P.Lc_fderiv_symm i hu v w]
    ring
  by_cases he : (S.chart i).symm z ∈ P.ends
  · have hc : ContinuousAt (fun u => fderiv ℝ (T.η i) u v w - fderiv ℝ (T.η i) u w v) z := by
      have := ((T.η_contDiffAt hz).fderiv_right (m := ∞) (by simp)).continuousAt
      exact ((this.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
        ((this.clm_apply continuousAt_const).clm_apply continuousAt_const)
    have h0 : (fun u => fderiv ℝ (T.η i) u v w - fderiv ℝ (T.η i) u w v) =ᶠ[𝓝[≠] z]
        fun _ => 0 := by
      filter_upwards [P.eventually_mem_O i hz] with u hu
      rw [hoff u hu, sub_self]
    have := tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h0)
      tendsto_const_nhds
    exact sub_eq_zero.1 this
  · exact hoff z ⟨hz, he⟩

theorem cov_fderiv_symm (q : ℂ →L[ℝ] ℝ) (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target)
    (v w : ℂ) :
    fderiv ℝ (fun u => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q (T.η i u)) z v w =
      fderiv ℝ (fun u => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q (T.η i u)) z w v := by
  set Q := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q
  have hd : DifferentiableAt ℝ (T.η i) z := (T.η_contDiffAt hz).differentiableAt (by simp)
  have hP : HasFDerivAt (fun u => Q (T.η i u)) (Q.comp (fderiv ℝ (T.η i) z)) z :=
    Q.hasFDerivAt.comp z hd.hasFDerivAt
  rw [hP.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Q, ContinuousLinearMap.compL_apply]
  rw [T.η_fderiv_symm i hz v w]

/-- **`ρ = Re Ω − J/2π`**: a closed `C^∞` real form on the whole surface. -/
def ρ : SmoothRealForm S where
  coeff i w := ChordLoop.reCov (T.η i w)
  smooth i := ChordLoop.reCov.contDiff.comp_contDiffOn (T.η_contDiffOn i)
  cocycle i j w hw := by
    rw [T.η_cocycle i j hw]
    rfl

/-- **`ρ₂ = Im Ω + R/2π`**: a closed `C^∞` real form on the whole surface. -/
def ρ₂ : SmoothRealForm S where
  coeff i w := ChordLoop.imCov (T.η i w)
  smooth i := ChordLoop.imCov.contDiff.comp_contDiffOn (T.η_contDiffOn i)
  cocycle i j w hw := by
    rw [T.η_cocycle i j hw]
    rfl

theorem ρ_isClosedForm : T.ρ.IsClosedForm := fun i _ hz v w =>
  T.cov_fderiv_symm reCLM i hz v w

theorem ρ₂_isClosedForm : T.ρ₂.IsClosedForm := fun i _ hz v w =>
  T.cov_fderiv_symm imCLM i hz v w

/-! ### Periods -/

/-- The `Ω`-period of a chart chain. -/
def period {n : ℕ} (C : ChartChain S n) : ℂ :=
  ∑ k, ∫ t in (0 : ℝ)..1, T.Ω (C.index k) (C.curve k t) * deriv (C.curve k) t

theorem η_off_supp {i : S.ι} {w : ℂ} (hs : (S.chart i).symm w ∉ P.supp)
    (hw : w ∈ (S.chart i).target) : T.η i w = T.Ω i w • (1 : ℂ →L[ℝ] ℂ) := by
  have he : (S.chart i).symm w ∉ P.ends := fun h => hs (P.V_subset_supp (P.ends_subset_V h))
  rw [T.η_of_notMem he, ηraw, P.Lc_eq_zero i hw hs, smul_zero (A := ℂ →L[ℝ] ℂ) kap, sub_zero]

theorem period_integrable {n : ℕ} (C : ChartChain S n) (hC : Disjoint (chainImage C) P.supp)
    (k : Fin (n + 1)) :
    IntervalIntegrable (fun t => T.Ω (C.index k) (C.curve k t) * deriv (C.curve k) t)
      volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  have hmem := C.mem k ht
  have hns : (S.chart (C.index k)).symm (C.curve k t) ∉ P.supp := fun h =>
    Set.disjoint_left.1 hC (mem_iUnion.2 ⟨k, t, by rwa [uIcc_of_le zero_le_one] at ht, rfl⟩) h
  have hne : (S.chart (C.index k)).symm (C.curve k t) ∉ P.ends := fun h =>
    hns (P.V_subset_supp (P.ends_subset_V h))
  refine ContinuousAt.continuousWithinAt ?_
  · exact ((T.holo _ _ hmem hne).continuousAt.comp ((C.smooth k).continuous.continuousAt)).mul
      ((C.smooth k).continuous_deriv le_rfl).continuousAt

theorem chainPeriod_ρ {n : ℕ} (C : ChartChain S n) (hC : Disjoint (chainImage C) P.supp) :
    T.ρ.chainPeriod C = (T.period C).re := by
  rw [SmoothRealForm.chainPeriod, period, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm (T.period_integrable C hC k)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hns : (S.chart (C.index k)).symm (C.curve k t) ∉ P.supp := fun h =>
    Set.disjoint_left.1 hC (mem_iUnion.2 ⟨k, t, by rwa [uIcc_of_le zero_le_one] at ht, rfl⟩) h
  change ChordLoop.reCov (T.η _ _) _ = _
  rw [T.η_off_supp hns (C.mem k ht)]
  simp [ChordLoop.reCov]

theorem chainPeriod_ρ₂ {n : ℕ} (C : ChartChain S n) (hC : Disjoint (chainImage C) P.supp) :
    T.ρ₂.chainPeriod C = (T.period C).im := by
  rw [SmoothRealForm.chainPeriod, period, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm (T.period_integrable C hC k)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hns : (S.chart (C.index k)).symm (C.curve k t) ∉ P.supp := fun h =>
    Set.disjoint_left.1 hC (mem_iUnion.2 ⟨k, t, by rwa [uIcc_of_le zero_le_one] at ht, rfl⟩) h
  change ChordLoop.imCov (T.η _ _) _ = _
  rw [T.η_off_supp hns (C.mem k ht)]
  simp [ChordLoop.imCov]

/-! ### The `∂̄`-pairing -/

/-- The pointwise algebra. -/
theorem cw_re_im_add (L : ℂ →L[ℝ] ℂ) (g : ℂ) :
    cw (ChordLoop.reCov L) (reMulCLM g) + cw (ChordLoop.imCov L) (reMulCLM (I * g)) =
      -2 * (dbarCoefficient L * g).im := by
  simp only [cw, ChordLoop.imCov, ChordLoop.reCov, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, reMulCLM_apply, dbarCoefficient_apply, imCLM_apply,
    reCLM_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat,
    Complex.re_ofNat, Complex.im_ofNat, one_mul, zero_mul, mul_one, mul_zero]
  norm_num
  ring

theorem dbar_η {j : S.ι} {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ P.V) :
    dbarCoefficient (T.η j w) = -kap * ∑ k, (P.seg k).thetaS j w := by
  have he : (S.chart j).symm w ∉ P.ends := fun h => hV (P.ends_subset_V h)
  rw [T.η_of_notMem he, ηraw, map_sub, map_smul, map_smul, P.dbarCoefficient_Lc j hw hV]
  simp only [dbarCoefficient_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
  rw [show (2 : ℂ)⁻¹ * (1 + I * I) = 0 by rw [I_mul_I]; ring]
  ring

/-- **The `∂̄`-pairing**: `∫ ρ ∧ Re g + ∫ ρ₂ ∧ Re (i g) = −Re (pathPeriod P g)`. -/
theorem wedge_identity [CompactSpace M] (Pt : ChartPartition S) (g : holForms S) :
    formWedge S Pt T.ρ (realPartForm g).toSmooth +
      formWedge S Pt T.ρ₂ (realPartForm (I • g)).toSmooth = -(pathPeriod P g).re := by
  letI := S.fintype
  set H : S.ι → P.ι → ℂ → ℂ := fun j k w =>
    ((Pt.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * (P.seg k).thetaS j w * g.1 j w
  have hρc : ∀ j, ContinuousOn (fun w => ((Pt.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ))
      (S.chart j).target := fun j =>
    continuous_ofReal.comp_continuousOn
      ((Pt.toPartitionOfUnity j).continuous.comp_continuousOn (S.chart j).continuousOn_symm)
  have hHint : ∀ j k, IntegrableOn (H j k) (S.chart j).target := fun j k =>
    integrableOn_target_of_vanishC j (((hρc j).mul ((P.seg k).thetaS_continuousOn j)).mul
      (g.2.1 j).continuousOn) (isClosed_tsupport _).isCompact (Pt.subordinate j) fun w _ hw => by
        simp only [H]
        rw [image_eq_zero_of_notMem_tsupport hw]
        simp
  have hsum : ∑ j, ∑ k, ∫ w in (S.chart j).target, H j k w = Real.pi * pathPeriod P g := by
    rw [Finset.sum_comm, pathPeriod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(P.seg k).thetaS_integral Pt g]
    ring
  have hpt : ∀ j, (∫ z in (S.chart j).target, Pt.toPartitionOfUnity j ((S.chart j).symm z) *
      cw (T.ρ.coeff j z) ((realPartForm g).toSmooth.coeff j z)) +
      (∫ z in (S.chart j).target, Pt.toPartitionOfUnity j ((S.chart j).symm z) *
      cw (T.ρ₂.coeff j z) ((realPartForm (I • g)).toSmooth.coeff j z)) =
      2 * (kap * ∑ k, ∫ w in (S.chart j).target, H j k w).im := by
    intro j
    have hint : Integrable (fun w => kap * ∑ k, H j k w) (volume.restrict (S.chart j).target) :=
      (integrable_finset_sum _ fun k _ => hHint j k).const_mul kap
    have him : (∫ w in (S.chart j).target, kap * ∑ k, H j k w).im =
        ∫ w in (S.chart j).target, (kap * ∑ k, H j k w).im := by
      have := integral_im hint
      simp only [RCLike.im_to_complex] at this
      exact this.symm
    rw [← integral_add (integrableOn_wedge_density Pt _ _ j) (integrableOn_wedge_density Pt _ _ j),
      ← integral_finset_sum _ fun k _ => hHint j k, ← integral_const_mul, him,
      ← integral_const_mul]
    have hnull : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ (S.chart j) '' P.V :=
      measure_eq_zero_iff_ae_notMem.mp ((P.V_finite.image _).countable.measure_zero volume)
    refine setIntegral_congr_ae (S.chart j).open_target.measurableSet ?_
    filter_upwards [hnull] with w hw hwT
    have hV : (S.chart j).symm w ∉ P.V := fun h => hw ⟨_, h, (S.chart j).right_inv hwT⟩
    change Pt.toPartitionOfUnity j ((S.chart j).symm w) *
        cw (ChordLoop.reCov (T.η j w)) (reMulCLM (g.1 j w)) +
      Pt.toPartitionOfUnity j ((S.chart j).symm w) *
        cw (ChordLoop.imCov (T.η j w)) (reMulCLM (I * g.1 j w)) = _
    rw [← mul_add, cw_re_im_add, T.dbar_η hwT hV]
    simp only [H, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im]
    ring
  unfold formWedge
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hpt j, ← Finset.mul_sum,
    ← Complex.im_sum, ← Finset.mul_sum, hsum, two_im_kap]

/-! ### Exact reciprocity -/

variable [CompactSpace M]

/-- **Exact reciprocity** (route D §5): for a symplectic marking whose loops avoid the chord
supports, with the Hodge input, zero `Ω`-A-periods, and an A-normalized holomorphic `f`:
`B_j Ω = pathPeriod P f`. -/
theorem period_b_eq_pathPeriod (hH : HodgeDecompositionExistsSmooth S) {κ : Type} [Fintype κ]
    [DecidableEq κ] (m : SymplecticMarking S κ)
    (hsupp : ∀ x, Disjoint (chainImage (m.a x).chain) P.supp ∧
      Disjoint (chainImage (m.b x).chain) P.supp)
    (hA : ∀ x, T.period (m.a x).chain = 0) (f : holForms S) (j : κ)
    (hf : ∀ x, m.A x f = if x = j then 1 else 0) :
    T.period (m.b j).chain = pathPeriod P f := by
  obtain ⟨Pt⟩ := exists_smoothChartPartition S
  have hA1 : ∀ x, T.ρ.chainPeriod (m.a x).chain = 0 := fun x => by
    rw [T.chainPeriod_ρ _ (hsupp x).1, hA x, Complex.zero_re]
  have hA2 : ∀ x, T.ρ₂.chainPeriod (m.a x).chain = 0 := fun x => by
    rw [T.chainPeriod_ρ₂ _ (hsupp x).1, hA x, Complex.zero_im]
  obtain ⟨w1, w2⟩ := TowerBilinearW.formWedge_normalized hH m Pt T.ρ T.ρ_isClosedForm hA1 f j hf
  obtain ⟨w3, w4⟩ := TowerBilinearW.formWedge_normalized hH m Pt T.ρ₂ T.ρ₂_isClosedForm hA2 f j hf
  have w5 := TowerBilinearW.formWedge_realPartForm_of_aPeriods_zero hH m Pt T.ρ₂
    T.ρ₂_isClosedForm hA2 (I • (I • f))
  have hsum5 : ∑ i, T.ρ₂.chainPeriod (m.b i).chain * (m.A i (I • (I • f))).re =
      -T.ρ₂.chainPeriod (m.b j).chain := by
    rw [Finset.sum_eq_single j]
    · rw [map_smul, map_smul, hf, if_pos rfl]; simp
    · intro i _ hij
      rw [map_smul, map_smul, hf, if_neg hij]; simp
    · simp
  rw [hsum5, neg_neg] at w5
  have e1 := T.wedge_identity Pt.toChartPartition f
  have e2 := T.wedge_identity Pt.toChartPartition (I • f)
  rw [w1, w4, add_zero, T.chainPeriod_ρ _ (hsupp j).2, neg_inj] at e1
  rw [w2, w5, zero_add, T.chainPeriod_ρ₂ _ (hsupp j).2, pathPeriod_smul] at e2
  apply Complex.ext
  · exact e1
  · rw [e2]
    simp [Complex.mul_re]

end ThirdKind

end ArithCoh.Jorgenson.Degeneration.TowerChordOpen
