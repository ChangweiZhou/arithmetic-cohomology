module

public import RequestProject.Theta.Surface.FaltingsThetaVanishing
public import RequestProject.Theta.Surface.AbelJacobiCurvature

/-!
# Riemann's theorem, layer R1: `θ(AJ(·) − e)` as a multivalued holomorphic function on `M`

Foundational layer of `docs/Jorgenson/RIEMANN_THEOREM_PLAN.md` (steps R1.1–R1.9), for an
arbitrary compact, Hausdorff, preconnected surface with a finite holomorphic atlas `S` and a
non-degenerate chain marking `m` (so in particular for `X_σ` with `xSigmaMarking`).

There is no universal cover: `θ(AJ(·) − e)` is read on holomorphic local lifts `L` of the
Abel–Jacobi map (`IsAJLiftChain`, from `FaltingsThetaVanishing.lean`). Two lifts differ by a
locally constant lattice vector, and `θ` is quasi-periodic with a nowhere-vanishing holomorphic
automorphy factor, so the zero set and the vanishing orders are well defined.

* `eventually_eq_zero_of_tendsto_periodLattice`: discreteness of the period lattice;
* `exists_isAJLiftChain_ball`, `exists_isAJLiftChain_at`: lifts exist on chart discs;
* `IsAJLiftChain.sub_mem_periodLattice`, **`IsAJLiftChain.eventually_sub_eq`**: two lifts differ by a locally
  constant lattice vector;
* `riemannTheta_add_periodLattice_fun`: the automorphy factor is holomorphic and non-vanishing;
* `IsAJLiftChain.analyticAt_theta`, **`IsAJLiftChain.analyticOrderAt_eq`**: the order of
  `θ(L(·) − e)` does not depend on the lift;
* **`thetaPullbackOrderChain_eq`**: `thetaPullbackOrderChain` is the analytic order on any lift;
  **`thetaPullbackOrderChain_eq_of_chart`**: the same in any chart containing `p`;
* `IsAJLiftChain.theta_eq_zero_iff`, `thetaPullbackOrderChain_eq_zero_iff`: zeros are the
  points with `AJ(p) − [e] ∈ Θ`;
* `continuous_abelJacobi`;
* **`thetaPullbackOrderChain_eq_top_iff`**: order `⊤` iff `AJ(·) − [e] ∈ Θ` near `p`;
* **`thetaPullbackOrderChain_ne_top`** (identity theorem on `M`): if `θ(AJ(·) − e) ≢ 0` every
  order is finite;
* **`finite_thetaZeros`**: then the zero set is finite;
* `thetaZeros_isClosed`, `eventually_not_mem_thetaZeros` (zeros are isolated).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u w

/-! ### Discreteness of the period lattice and the automorphy factor -/

section Lattice

variable {κ : Type w} [Fintype κ]

/-- A lattice-valued function that tends to `0` is eventually `0`. -/
theorem eventually_eq_zero_of_tendsto_periodLattice {Ω : Matrix κ κ ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) {α : Type*} {l : Filter α} {f : α → κ → ℂ}
    (hf : Tendsto f l (𝓝 0)) (hmem : ∀ᶠ a in l, f a ∈ periodLattice Ω) :
    ∀ᶠ a in l, f a = 0 := by
  have hd : DiscreteTopology ((periodLattice Ω : Set (κ → ℂ))) :=
    periodLattice_discreteTopology hΩ
  have h0 : 𝓝[≠] (0 : κ → ℂ) ⊓ 𝓟 (periodLattice Ω : Set (κ → ℂ)) = ⊥ :=
    discreteTopology_subtype_iff.1 hd 0 (zero_mem _)
  have ht : Tendsto f l (𝓝 0 ⊓ 𝓟 (periodLattice Ω : Set (κ → ℂ))) :=
    tendsto_inf.2 ⟨hf, tendsto_principal.2 hmem⟩
  rw [← nhdsNE_sup_pure, inf_sup_right, h0, bot_sup_eq] at ht
  exact tendsto_pure.1 (ht.mono_right inf_le_left)

/-- **Quasi-periodicity with a holomorphic, nowhere-vanishing automorphy factor.** -/
theorem riemannTheta_add_periodLattice_fun {Ω : Matrix κ κ ℂ} (hΩ : Ω.IsSymm) {v : κ → ℂ}
    (hv : v ∈ periodLattice Ω) :
    ∃ c : (κ → ℂ) → ℂ, Differentiable ℂ c ∧ (∀ z, c z ≠ 0) ∧
      ∀ z, riemannTheta Ω (z + v) = c z * riemannTheta Ω z := by
  obtain ⟨a, b, rfl⟩ := (mem_periodLattice_iff Ω v).1 hv
  refine ⟨fun z => cexp (-π * I * thetaQuad Ω (intVec b) - 2 * π * I * thetaPair (intVec b) z),
    ?_, fun z => Complex.exp_ne_zero _, fun z => ?_⟩
  · simp only [thetaPair]
    fun_prop
  · rw [← add_assoc, riemannTheta_add_lattice hΩ z a b]

end Lattice

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ) (p₀ : M)

/-! ### Local lifts -/

/-- **Lifts exist on chart discs**, with derivative the A-normalised basis. -/
theorem exists_isAJLiftChain_ball (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    ∃ r > 0, ∃ L : ℂ → κ → ℂ, m.IsAJLiftChain p₀ i (Metric.ball z r) L ∧
      ∀ w ∈ Metric.ball z r, HasDerivAt L (fun j => (m.normalizedBasis j).1 i w) w := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target z hz
  have hp : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
  have hball' : Metric.ball (S.chart i ((S.chart i).symm z)) r ⊆ (S.chart i).target := by
    rwa [hcz]
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hp hball'
  rw [hcz] at hF hAJ
  exact ⟨r, hr, F, ⟨Metric.isOpen_ball, hball,
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt,
    fun w hw => (hAJ w hw).symm⟩, hF⟩

/-- A lift exists at every point, in the chosen chart. -/
theorem exists_isAJLiftChain_at (p : M) :
    ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧ S.chart (atlasChartIdx S p) p ∈ U := by
  obtain ⟨r, hr, L, hL, -⟩ := m.exists_isAJLiftChain_ball p₀ (atlasChartIdx S p)
    ((S.chart _).map_source (mem_atlasChartIdx S p))
  exact ⟨_, L, hL, Metric.mem_ball_self hr⟩

variable {m p₀}

theorem IsAJLiftChain.isOpen {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) : IsOpen U := h.1

theorem IsAJLiftChain.subset_target {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) : U ⊆ (S.chart i).target := h.2.1

theorem IsAJLiftChain.differentiableOn {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) : DifferentiableOn ℂ L U := h.2.2.1

theorem IsAJLiftChain.mk_eq {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) {z : ℂ} (hz : z ∈ U) :
    Jac.mk _ (L z) = m.abelJacobi p₀ ((S.chart i).symm z) := h.2.2.2 z hz

/-- Two lifts differ by a lattice vector. -/
theorem IsAJLiftChain.sub_mem_periodLattice {i : S.ι} {U₁ U₂ : Set ℂ} {L₁ L₂ : ℂ → κ → ℂ}
    (h₁ : m.IsAJLiftChain p₀ i U₁ L₁) (h₂ : m.IsAJLiftChain p₀ i U₂ L₂) {z : ℂ}
    (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) : L₁ z - L₂ z ∈ periodLattice m.periodMatrix :=
  (Jac.mk_eq_mk_iff _ _ _).1 ((h₁.mk_eq hz₁).trans (h₂.mk_eq hz₂).symm)

/-- **Two lifts differ by a locally constant lattice vector.** -/
theorem IsAJLiftChain.eventually_sub_eq {i : S.ι} {U₁ U₂ : Set ℂ} {L₁ L₂ : ℂ → κ → ℂ}
    (h₁ : m.IsAJLiftChain p₀ i U₁ L₁) (h₂ : m.IsAJLiftChain p₀ i U₂ L₂) {z : ℂ}
    (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) : ∀ᶠ w in 𝓝 z, L₁ w - L₂ w = L₁ z - L₂ z := by
  have hU : ∀ᶠ w in 𝓝 z, w ∈ U₁ ∩ U₂ := (h₁.isOpen.inter h₂.isOpen).mem_nhds ⟨hz₁, hz₂⟩
  have hc : ContinuousAt (fun w => L₁ w - L₂ w) z :=
    ((h₁.differentiableOn.differentiableAt (h₁.isOpen.mem_nhds hz₁)).continuousAt).sub
      ((h₂.differentiableOn.differentiableAt (h₂.isOpen.mem_nhds hz₂)).continuousAt)
  have ht : Tendsto (fun w => (L₁ w - L₂ w) - (L₁ z - L₂ z)) (𝓝 z) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 hc.tendsto
  have hmem : ∀ᶠ w in 𝓝 z, (L₁ w - L₂ w) - (L₁ z - L₂ z) ∈ periodLattice m.periodMatrix :=
    hU.mono fun w hw => _root_.sub_mem (h₁.sub_mem_periodLattice h₂ hw.1 hw.2) (h₁.sub_mem_periodLattice h₂ hz₁ hz₂)
  filter_upwards [eventually_eq_zero_of_tendsto_periodLattice m.isSiegel.2 ht hmem] with w hw
  exact sub_eq_zero.1 hw

/-- `θ(L(·) − e)` is holomorphic on the domain of a lift. -/
theorem IsAJLiftChain.differentiableOn_theta {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (e : κ → ℂ) :
    DifferentiableOn ℂ (fun w => riemannTheta m.periodMatrix (L w - e)) U := fun w hw =>
  ((riemannTheta_differentiable m.isSiegel.2) _).comp_differentiableWithinAt w
    ((h.differentiableOn w hw).sub_const e)

theorem IsAJLiftChain.analyticAt_theta {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (e : κ → ℂ) {z : ℂ} (hz : z ∈ U) :
    AnalyticAt ℂ (fun w => riemannTheta m.periodMatrix (L w - e)) z :=
  (h.differentiableOn_theta e).analyticAt (h.isOpen.mem_nhds hz)

/-- **The vanishing order of `θ(L(·) − e)` does not depend on the lift.** -/
theorem IsAJLiftChain.analyticOrderAt_eq {i : S.ι} {U₁ U₂ : Set ℂ} {L₁ L₂ : ℂ → κ → ℂ}
    (h₁ : m.IsAJLiftChain p₀ i U₁ L₁) (h₂ : m.IsAJLiftChain p₀ i U₂ L₂) (e : κ → ℂ) {z : ℂ}
    (hz₁ : z ∈ U₁) (hz₂ : z ∈ U₂) :
    analyticOrderAt (fun w => riemannTheta m.periodMatrix (L₁ w - e)) z =
      analyticOrderAt (fun w => riemannTheta m.periodMatrix (L₂ w - e)) z := by
  obtain ⟨c, hcd, hc0, hc⟩ :=
    riemannTheta_add_periodLattice_fun m.isSiegel.1 (h₁.sub_mem_periodLattice h₂ hz₁ hz₂)
  have hca : AnalyticAt ℂ (fun w => c (L₂ w - e)) z := by
    have hd : DifferentiableOn ℂ (fun w => c (L₂ w - e)) U₂ := fun w hw =>
      (hcd _).comp_differentiableWithinAt w ((h₂.differentiableOn w hw).sub_const e)
    exact hd.analyticAt (h₂.isOpen.mem_nhds hz₂)
  have hev : (fun w => riemannTheta m.periodMatrix (L₁ w - e)) =ᶠ[𝓝 z]
      (fun w => c (L₂ w - e)) * fun w => riemannTheta m.periodMatrix (L₂ w - e) := by
    filter_upwards [h₁.eventually_sub_eq h₂ hz₁ hz₂] with w hw
    have : L₁ w - e = (L₂ w - e) + (L₁ z - L₂ z) := by rw [← hw]; abel
    simp only [Pi.mul_apply]
    rw [this, hc]
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hca (h₂.analyticAt_theta e hz₂),
    hca.analyticOrderAt_eq_zero.2 (hc0 _), zero_add]

/-- **`thetaPullbackOrderChain` is the analytic order on any lift** in the chosen chart. -/
theorem thetaPullbackOrderChain_eq (e : κ → ℂ) (p : M) {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ (atlasChartIdx S p) U L) (hp : S.chart (atlasChartIdx S p) p ∈ U) :
    m.thetaPullbackOrderChain p₀ e p =
      analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
        (S.chart (atlasChartIdx S p) p) := by
  unfold thetaPullbackOrderChain
  have hset : {n | ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧
      S.chart (atlasChartIdx S p) p ∈ U ∧
      analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
        (S.chart (atlasChartIdx S p) p) = n} =
      {analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
        (S.chart (atlasChartIdx S p) p)} := by
    ext n
    constructor
    · rintro ⟨U', L', h', hp', rfl⟩
      exact h'.analyticOrderAt_eq h e hp' hp
    · rintro rfl
      exact ⟨U, L, h, hp, rfl⟩
  rw [hset, sInf_singleton]

/-- On a lift, `θ(L(z) − e) = 0` iff `AJ(φᵢ⁻¹ z) − [e] ∈ Θ`. -/
theorem IsAJLiftChain.theta_eq_zero_iff {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (e : κ → ℂ) {z : ℂ} (hz : z ∈ U) :
    riemannTheta m.periodMatrix (L z - e) = 0 ↔
      m.abelJacobi p₀ ((S.chart i).symm z) - Jac.mk _ e ∈ thetaDivisor m.periodMatrix := by
  rw [← h.mk_eq hz, ← map_sub, mk_mem_thetaDivisor_iff m.isSiegel.1]

/-- **Order `0` iff `AJ(p) − [e] ∉ Θ`.** -/
theorem thetaPullbackOrderChain_eq_zero_iff (e : κ → ℂ) (p : M) :
    m.thetaPullbackOrderChain p₀ e p = 0 ↔
      m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix := by
  obtain ⟨U, L, h, hp⟩ := m.exists_isAJLiftChain_at p₀ p
  rw [thetaPullbackOrderChain_eq e p h hp, (h.analyticAt_theta e hp).analyticOrderAt_eq_zero,
    Ne, h.theta_eq_zero_iff e hp, (S.chart _).left_inv (mem_atlasChartIdx S p)]

/-- **Chart independence of the order**: `thetaPullbackOrderChain` may be read on any lift in
any chart containing `p`. -/
theorem thetaPullbackOrderChain_eq_of_chart (e : κ → ℂ) {p : M} {i : S.ι}
    (hp : p ∈ (S.chart i).source) {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (hpU : S.chart i p ∈ U) :
    m.thetaPullbackOrderChain p₀ e p =
      analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e)) (S.chart i p) := by
  set j := atlasChartIdx S p
  have hpj : p ∈ (S.chart j).source := mem_atlasChartIdx S p
  set τ := transition S.chart j i
  have hcτ : S.chart j p ∈ τ.source := by
    refine ⟨(S.chart j).map_source hpj, ?_⟩
    change (S.chart j).symm (S.chart j p) ∈ (S.chart i).source
    rw [(S.chart j).left_inv hpj]; exact hp
  have hτc : τ (S.chart j p) = S.chart i p := by
    change S.chart i ((S.chart j).symm (S.chart j p)) = _
    rw [(S.chart j).left_inv hpj]
  have hτd : DifferentiableOn ℂ τ τ.source :=
    (ArithCoh.Jorgenson.Degeneration.Conformal.groupoid_contDiff (S.holo j i)).differentiableOn
      (by simp)
  set V := τ.source ∩ τ ⁻¹' U
  have hVo : IsOpen V := τ.continuousOn.isOpen_inter_preimage τ.open_source h.isOpen
  have hlift : m.IsAJLiftChain p₀ j V (L ∘ τ) := by
    refine ⟨hVo, fun z hz => hz.1.1, fun z hz => ?_, fun z hz => ?_⟩
    · exact ((h.differentiableOn.differentiableAt (h.isOpen.mem_nhds hz.2)).comp z
        (hτd.differentiableAt (τ.open_source.mem_nhds hz.1))).differentiableWithinAt
    · rw [Function.comp_apply, h.mk_eq hz.2]
      change m.abelJacobi p₀ ((S.chart i).symm (S.chart i ((S.chart j).symm z))) = _
      have hz2 : (S.chart j).symm z ∈ (S.chart i).source := hz.1.2
      rw [(S.chart i).left_inv hz2]
  have hcV : S.chart j p ∈ V := ⟨hcτ, by rw [mem_preimage, hτc]; exact hpU⟩
  rw [thetaPullbackOrderChain_eq e p hlift hcV]
  have hτa : AnalyticAt ℂ τ (S.chart j p) := hτd.analyticAt (τ.open_source.mem_nhds hcτ)
  have hτ' : deriv τ (S.chart j p) ≠ 0 :=
    ArithCoh.Jorgenson.Degeneration.Conformal.transition_deriv_ne_zero S.chart S.holo j i hcτ
  have := analyticOrderAt_comp_of_deriv_ne_zero
    (f := fun z => riemannTheta m.periodMatrix (L z - e)) hτa hτ'
  rw [hτc] at this
  exact this

variable (m p₀) in
/-- **The Abel–Jacobi map is continuous.** -/
theorem continuous_abelJacobi : Continuous (m.abelJacobi p₀) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hp := mem_atlasChartIdx S p
  obtain ⟨r, hr, L, hL, -⟩ := m.exists_isAJLiftChain_ball p₀ (atlasChartIdx S p)
    ((S.chart _).map_source hp)
  have hev : (fun q => Jac.mk _ (L (S.chart (atlasChartIdx S p) q))) =ᶠ[𝓝 p]
      m.abelJacobi p₀ := by
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ (S.chart (atlasChartIdx S p)).source :=
      (S.chart _).open_source.mem_nhds hp
    have h2 : ∀ᶠ q in 𝓝 p, S.chart (atlasChartIdx S p) q ∈
        Metric.ball (S.chart (atlasChartIdx S p) p) r :=
      (S.chart _).continuousAt hp (Metric.ball_mem_nhds _ hr)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hL.mk_eq hq2, (S.chart _).left_inv hq1]
  refine ContinuousAt.congr ?_ hev
  exact (Jac.continuous_mk _).continuousAt.comp
    ((((hL.differentiableOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt)).comp
      ((S.chart _).continuousAt hp))

variable (m p₀) in
/-- The zero set `{p | AJ(p) − [e] ∈ Θ}`. -/
def thetaZeros (e : κ → ℂ) : Set M :=
  {p | m.abelJacobi p₀ p - Jac.mk _ e ∈ thetaDivisor m.periodMatrix}

theorem mem_thetaZeros {e : κ → ℂ} {p : M} :
    p ∈ m.thetaZeros p₀ e ↔ m.abelJacobi p₀ p - Jac.mk _ e ∈ thetaDivisor m.periodMatrix :=
  Iff.rfl

theorem thetaZeros_isClosed (e : κ → ℂ) : IsClosed (m.thetaZeros p₀ e) :=
  (thetaDivisor_isClosed m.isSiegel).preimage
    ((continuous_abelJacobi m p₀).sub continuous_const)

/-- **Order `⊤` iff `AJ(·) − [e] ∈ Θ` near `p`** (a chart-free description). -/
theorem thetaPullbackOrderChain_eq_top_iff (e : κ → ℂ) (p : M) :
    m.thetaPullbackOrderChain p₀ e p = ⊤ ↔ ∀ᶠ q in 𝓝 p, q ∈ m.thetaZeros p₀ e := by
  obtain ⟨U, L, h, hpU⟩ := m.exists_isAJLiftChain_at p₀ p
  have hp := mem_atlasChartIdx S p
  set φ := S.chart (atlasChartIdx S p)
  rw [thetaPullbackOrderChain_eq e p h hpU, analyticOrderAt_eq_top]
  have hU : ∀ᶠ z in 𝓝 (φ p), z ∈ U := h.isOpen.mem_nhds hpU
  constructor
  · intro hz
    have h1 : ∀ᶠ q in 𝓝 p, φ q ∈ U ∧ riemannTheta m.periodMatrix (L (φ q) - e) = 0 :=
      φ.continuousAt hp (hU.and hz)
    filter_upwards [h1, φ.open_source.mem_nhds hp] with q hq hqs
    have := (h.theta_eq_zero_iff e hq.1).1 hq.2
    rwa [φ.left_inv hqs] at this
  · intro hq
    have h1 : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∈ m.thetaZeros p₀ e := by
      have := φ.continuousAt_symm (φ.map_source hp)
      rw [ContinuousAt, φ.left_inv hp] at this
      exact this hq
    filter_upwards [hU, h1] with z hz hz1
    exact (h.theta_eq_zero_iff e hz).2 hz1

/-- Transfer of punctured non-vanishing from a chart to `M`. -/
theorem IsAJLiftChain.eventually_not_mem_thetaZeros {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (e : κ → ℂ) {p : M} (hp : p ∈ (S.chart i).source)
    (hpU : S.chart i p ∈ U)
    (hne : ∀ᶠ z in 𝓝[≠] (S.chart i p), riemannTheta m.periodMatrix (L z - e) ≠ 0) :
    ∀ᶠ q in 𝓝[≠] p, q ∉ m.thetaZeros p₀ e := by
  rw [eventually_nhdsWithin_iff] at hne ⊢
  have hU : ∀ᶠ z in 𝓝 (S.chart i p), z ∈ U := h.isOpen.mem_nhds hpU
  have h1 := (S.chart i).continuousAt hp (hU.and hne)
  filter_upwards [h1, (S.chart i).open_source.mem_nhds hp] with q hq hqs hqp
  have hne' : S.chart i q ≠ S.chart i p := fun heq => hqp ((S.chart i).injOn hqs hp heq)
  have := hq.2 hne'
  rwa [Ne, h.theta_eq_zero_iff e hq.1, (S.chart i).left_inv hqs] at this

/-- At a point of finite order, the zeros are isolated. -/
theorem eventually_not_mem_thetaZeros (e : κ → ℂ) {p : M}
    (hp : m.thetaPullbackOrderChain p₀ e p ≠ ⊤) :
    ∀ᶠ q in 𝓝[≠] p, q ∉ m.thetaZeros p₀ e := by
  obtain ⟨U, L, h, hpU⟩ := m.exists_isAJLiftChain_at p₀ p
  rcases (h.analyticAt_theta e hpU).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd (by rw [thetaPullbackOrderChain_eq e p h hpU, analyticOrderAt_eq_top]; exact h0)
      hp
  · exact h.eventually_not_mem_thetaZeros e (mem_atlasChartIdx S p) hpU h0

/-- **Identity theorem on `M`**: if `θ(AJ(·) − e) ≢ 0`, every vanishing order is finite. -/
theorem thetaPullbackOrderChain_ne_top (e : κ → ℂ)
    (he : ∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix) (p : M) :
    m.thetaPullbackOrderChain p₀ e p ≠ ⊤ := by
  set T : Set M := {p | ∀ᶠ q in 𝓝 p, q ∈ m.thetaZeros p₀ e}
  have hTo : IsOpen T := isOpen_setOf_eventually_nhds
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨U, L, h, hpU⟩ := m.exists_isAJLiftChain_at p₀ p
    rcases (h.analyticAt_theta e hpU).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · have : m.thetaPullbackOrderChain p₀ e p = ⊤ := by
        rw [thetaPullbackOrderChain_eq e p h hpU, analyticOrderAt_eq_top]; exact h0
      exact (m.thetaPullbackOrderChain_eq_top_iff e p).1 this
    · have hiso := h.eventually_not_mem_thetaZeros e (mem_atlasChartIdx S p) hpU h0
      rw [eventually_nhdsWithin_iff] at hiso
      obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 hiso
      obtain ⟨q, hqV, hqT⟩ := mem_closure_iff.1 hp V hVo hpV
      by_cases hqp : q = p
      · exact hqp ▸ hqT
      · exact absurd hqT.self_of_nhds (hV q hqV hqp)
  rcases isClopen_iff.1 ⟨hTc, hTo⟩ with hT | hT
  · intro htop
    have : p ∈ T := (m.thetaPullbackOrderChain_eq_top_iff e p).1 htop
    rw [hT] at this
    exact this
  · obtain ⟨p₁, hp₁⟩ := he
    have : p₁ ∈ T := hT ▸ mem_univ p₁
    exact absurd this.self_of_nhds hp₁

/-- **The zero set of `θ(AJ(·) − e)` is finite** when `θ(AJ(·) − e) ≢ 0`. -/
theorem finite_thetaZeros (e : κ → ℂ)
    (he : ∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix) :
    (m.thetaZeros p₀ e).Finite := by
  refine (m.thetaZeros_isClosed e).isCompact.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro p _
  rw [inf_principal_eq_bot]
  exact eventually_not_mem_thetaZeros e (thetaPullbackOrderChain_ne_top e he p)

end NondegChainMarking

end ArithCoh.Theta
