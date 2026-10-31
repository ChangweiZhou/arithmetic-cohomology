module

public import RequestProject.Theta.Support.ReciprocityStokes
public import RequestProject.Theta.Support.ReciprocityPlanar

/-!
# Reciprocity toolkit, layer 2: the residue pairing and the residue theorem (R1)

A **meromorphic differential with poles of order `≤ 2`** on the abstract atlas (`MeroDiff S`) is
a family of chart coefficients `ηᵢ`, holomorphic with the cocycle `ηᵢ = τ' · ηⱼ ∘ τ` off a finite
pole set, whose coefficient in the canonical chart `atlasChartIdx S p` at a pole `p`, centre
`c = φ_p(p)`, is `s_p (z − c)⁻² + r_p (z − c)⁻¹ + G(z)` with `G` holomorphic at `c`. `r_p` is
the residue, `s_p` the double-pole coefficient (both in the canonical chart).

* **`sum_integral_dbar_mul_meroDiff`** (the residue pairing): for `F : M → ℂ` smooth in every chart
  and holomorphic near the poles,
  `∫_M ∂̄F ∧ η = −π Σ_p (r_p F(p) + s_p (F ∘ φ_p⁻¹)′(c_p))`.
  This is the polygon-free form of `∮_{∂(M ∖ discs)} F η = 2πi Σ Res(F η)`: no cutting along
  loops, only cutoffs `b_p` around the poles and the Stokes theorem of `ReciprocityStokes`.
* **`sum_res_eq_zero`** (R1, the residue theorem): `Σ_p r_p = 0` (take `F = 1`).

Proof of the pairing: with transported bumps `b_p` (pairwise disjoint supports, `b_p = 1` near `p`)
and `Φ = (1 − Σ b_p) F`, `Φ` vanishes near the poles, so `∫_M ∂̄Φ ∧ η = 0`; the terms
`∫_M ∂̄(b_p F) ∧ η` localise to the chart of `p`, where `integral_localDbar_mul_principal` gives
`−π (r_p F(p) + s_p F′(c_p))`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff Distributions

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar dbarCoefficient)
open ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

variable (S) in
/-- The centre of the canonical chart at `p`. -/
abbrev ctr (p : M) : ℂ := S.chart (atlasChartIdx S p) p

variable (S) in
/-- A meromorphic differential with poles of order `≤ 2` at finitely many points, given by chart
coefficients; `res p`, `dbl p` are the coefficients of `(z − c)⁻¹`, `(z − c)⁻²` in the canonical
chart `atlasChartIdx S p` at a pole `p`. -/
structure MeroDiff where
  coeff : S.ι → ℂ → ℂ
  poles : Finset M
  holOn : HolOn S coeff (↑poles)ᶜ
  res : M → ℂ
  dbl : M → ℂ
  principal : ∀ p ∈ poles, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (ctr S p) ∧
    ∀ᶠ z in 𝓝[≠] (ctr S p), coeff (atlasChartIdx S p) z =
      dbl p * ((z - ctr S p) ^ 2)⁻¹ + res p * (z - ctr S p)⁻¹ + G z

/-- A holomorphic form is a meromorphic differential without poles. -/
def MeroDiff.ofHolForm (f : holForms S) : MeroDiff S where
  coeff := f.1
  poles := ∅
  holOn := (holOn_holForm f).mono (subset_univ _)
  res _ := 0
  dbl _ := 0
  principal p hp := absurd hp (Finset.notMem_empty p)

/-- A disc around `p` in the canonical chart adapted to `η`, `F` and a neighbourhood `U`. -/
structure PoleDisc (η : MeroDiff S) (F : M → ℂ) (U : Set M) (p : M) where
  R : ℝ
  R_pos : 0 < R
  ball_sub : Metric.ball (ctr S p) (2 * R) ⊆ (S.chart (atlasChartIdx S p)).target
  sub_U : (S.chart (atlasChartIdx S p)).symm '' Metric.ball (ctr S p) (2 * R) ⊆ U
  noPole : ∀ w ∈ Metric.ball (ctr S p) (2 * R), w ≠ ctr S p →
    (S.chart (atlasChartIdx S p)).symm w ∉ η.poles
  F_an : p ∈ η.poles → ∀ w ∈ Metric.ball (ctr S p) (2 * R),
    AnalyticAt ℂ (F ∘ (S.chart (atlasChartIdx S p)).symm) w
  G : ℂ → ℂ
  G_an : ∀ w ∈ Metric.ball (ctr S p) (2 * R), AnalyticAt ℂ G w
  expand : p ∈ η.poles → ∀ w ∈ Metric.ball (ctr S p) (2 * R), w ≠ ctr S p →
    η.coeff (atlasChartIdx S p) w =
      η.dbl p * ((w - ctr S p) ^ 2)⁻¹ + η.res p * (w - ctr S p)⁻¹ + G w

theorem exists_poleDisc (η : MeroDiff S) {F : M → ℂ}
    (hFhol : ∀ p ∈ η.poles, AnalyticAt ℂ (F ∘ (S.chart (atlasChartIdx S p)).symm) (ctr S p))
    (p : M) {U : Set M} (hU : U ∈ 𝓝 p) : Nonempty (PoleDisc η F U p) := by
  classical
  set i := atlasChartIdx S p
  set c := ctr S p
  have hp : p ∈ (S.chart i).source := mem_atlasChartIdx S p
  have hc : c ∈ (S.chart i).target := (S.chart i).map_source hp
  have hsc : (S.chart i).symm c = p := (S.chart i).left_inv hp
  have hsymm : ContinuousAt (S.chart i).symm c := (S.chart i).continuousAt_symm hc
  have h1 : ∀ᶠ w in 𝓝 c, w ∈ (S.chart i).target := (S.chart i).open_target.mem_nhds hc
  have h2 : ∀ᶠ w in 𝓝 c, (S.chart i).symm w ∈ U := hsymm.preimage_mem_nhds (by rwa [hsc])
  have h3 : ∀ᶠ w in 𝓝 c, (S.chart i).symm w ∉ (↑(η.poles.erase p) : Set M) :=
    hsymm.preimage_mem_nhds (t := (↑(η.poles.erase p) : Set M)ᶜ) (by
      rw [hsc]
      exact (η.poles.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  have h4 : ∀ᶠ w in 𝓝 c, p ∈ η.poles → AnalyticAt ℂ (F ∘ (S.chart i).symm) w := by
    by_cases hpP : p ∈ η.poles
    · filter_upwards [(hFhol p hpP).eventually_analyticAt] with w hw _ using hw
    · exact Eventually.of_forall fun w h => absurd h hpP
  have h5 : ∃ G : ℂ → ℂ, ∀ᶠ w in 𝓝 c, AnalyticAt ℂ G w ∧ (p ∈ η.poles → w ≠ c →
      η.coeff i w = η.dbl p * ((w - c) ^ 2)⁻¹ + η.res p * (w - c)⁻¹ + G w) := by
    by_cases hpP : p ∈ η.poles
    · obtain ⟨G, hGa, hexp⟩ := η.principal p hpP
      refine ⟨G, ?_⟩
      filter_upwards [hGa.eventually_analyticAt, eventually_nhdsWithin_iff.1 hexp] with w hw hw'
      exact ⟨hw, fun _ hne => hw' hne⟩
    · exact ⟨0, Eventually.of_forall fun w => ⟨analyticAt_const, fun h => absurd h hpP⟩⟩
  obtain ⟨G, hG⟩ := h5
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (h3.and (h4.and hG))))
  have he : 2 * (ε / 2) = ε := by ring
  refine ⟨⟨ε / 2, half_pos hε, ?_, ?_, ?_, ?_, G, ?_, ?_⟩⟩
  · intro w hw; rw [he] at hw; exact (hball w hw).1
  · rintro _ ⟨w, hw, rfl⟩; rw [he] at hw; exact (hball w hw).2.1
  · intro w hw hne
    rw [he] at hw
    have hb := hball w hw
    intro hmem
    by_cases hwp : (S.chart i).symm w = p
    · apply hne
      rw [← (S.chart i).right_inv hb.1, hwp]
    · exact hb.2.2.1 (Finset.mem_erase.2 ⟨hwp, hmem⟩)
  · intro hpP w hw; rw [he] at hw; exact (hball w hw).2.2.2.1 hpP
  · intro w hw; rw [he] at hw; exact ((hball w hw).2.2.2.2).1
  · intro hpP w hw hne; rw [he] at hw; exact ((hball w hw).2.2.2.2).2 hpP hne

namespace PoleDisc

variable {η : MeroDiff S} {F : M → ℂ} {U : Set M} {p : M} (D : PoleDisc η F U p)

/-- The bump `= 1` on `B̄(c, R/2)`, supported in `B̄(c, R)`. -/
def bumpF : ContDiffBump (ctr S p) := ⟨D.R / 2, D.R, half_pos D.R_pos, half_lt_self D.R_pos⟩

/-- The bump as a real function on the chart. -/
def bump (z : ℂ) : ℝ := D.bumpF z

/-- The bump transported to `M`. -/
def bumpM : M → ℝ := chartPull (atlasChartIdx S p) D.bump

/-- Support of the bump. -/
def Kset : Set M := (S.chart (atlasChartIdx S p)).symm '' Metric.closedBall (ctr S p) D.R

/-- Where the bump is `1`. -/
def Nset : Set M := (S.chart (atlasChartIdx S p)).symm '' Metric.ball (ctr S p) (D.R / 2)

/-- The whole disc. -/
def Dset : Set M := (S.chart (atlasChartIdx S p)).symm '' Metric.ball (ctr S p) (2 * D.R)

theorem contDiff_bump : ContDiff ℝ ∞ D.bump := D.bumpF.contDiff

theorem bump_eq_zero {z : ℂ} (hz : z ∉ Metric.closedBall (ctr S p) D.R) : D.bump z = 0 := by
  have : z ∉ tsupport D.bumpF := by rw [D.bumpF.tsupport_eq]; exact hz
  exact image_eq_zero_of_notMem_tsupport this

theorem bump_eq_one {z : ℂ} (hz : z ∈ Metric.closedBall (ctr S p) (D.R / 2)) : D.bump z = 1 :=
  D.bumpF.one_of_mem_closedBall hz

theorem closedBall_sub_ball : Metric.closedBall (ctr S p) D.R ⊆ Metric.ball (ctr S p) (2 * D.R) :=
  Metric.closedBall_subset_ball (by linarith [D.R_pos])

theorem closedBall_sub_target :
    Metric.closedBall (ctr S p) D.R ⊆ (S.chart (atlasChartIdx S p)).target :=
  D.closedBall_sub_ball.trans D.ball_sub

theorem chartSmooth_bumpM : ChartSmooth S D.bumpM :=
  chartSmooth_chartPull D.contDiff_bump (isCompact_closedBall _ _) D.closedBall_sub_target
    fun _ hz => D.bump_eq_zero hz

theorem bumpM_eq_zero {q : M} (hq : q ∉ D.Kset) : D.bumpM q = 0 :=
  chartPull_eq_zero (fun _ hz => D.bump_eq_zero hz) hq

theorem isCompact_Kset : IsCompact D.Kset :=
  isCompact_symm_image (isCompact_closedBall _ _) D.closedBall_sub_target

theorem Kset_sub_source : D.Kset ⊆ (S.chart (atlasChartIdx S p)).source :=
  symm_image_subset_source D.closedBall_sub_target

theorem Kset_sub_Dset : D.Kset ⊆ D.Dset := image_mono D.closedBall_sub_ball

theorem Nset_sub_Dset : D.Nset ⊆ D.Dset :=
  image_mono (Metric.ball_subset_ball (by linarith [D.R_pos]))

theorem Dset_sub_U : D.Dset ⊆ U := D.sub_U

theorem isOpen_Nset : IsOpen D.Nset :=
  (S.chart (atlasChartIdx S p)).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    ((Metric.ball_subset_ball (by linarith [D.R_pos])).trans D.ball_sub)

theorem mem_Nset : p ∈ D.Nset :=
  ⟨ctr S p, Metric.mem_ball_self (half_pos D.R_pos),
    (S.chart _).left_inv (mem_atlasChartIdx S p)⟩

theorem bumpM_eq_one {q : M} (hq : q ∈ D.Nset) : D.bumpM q = 1 := by
  obtain ⟨w, hw, rfl⟩ := hq
  have hwt : w ∈ (S.chart (atlasChartIdx S p)).target :=
    D.ball_sub (Metric.ball_subset_ball (by linarith [D.R_pos]) hw)
  rw [bumpM, chartPull_symm hwt]
  exact D.bump_eq_one (Metric.ball_subset_closedBall hw)

/-- `∂̄F = 0` at the chart points of the disc of a pole. -/
theorem localDbar_F_eq_zero (hF : ChartSmoothC S F) (hp : p ∈ η.poles) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) (hD : (S.chart i).symm z ∈ D.Dset) :
    localDbar (F ∘ (S.chart i).symm) z = 0 := by
  obtain ⟨w, hw, hwz⟩ := hD
  set j := atlasChartIdx S p
  have hwt : w ∈ (S.chart j).target := D.ball_sub hw
  have hzs : (S.chart i).symm z ∈ (S.chart j).source := hwz ▸ (S.chart j).map_target hwt
  have hτ : z ∈ (transition S.chart i j).source := ⟨hz, hzs⟩
  have hτz : transition S.chart i j z = w := by
    change S.chart j ((S.chart i).symm z) = w
    rw [← hwz, (S.chart j).right_inv hwt]
  rw [localDbar_comp_symm_transition hF hτ, hτz,
    localDbar_eq_zero_of_holo (D.F_an hp w hw).differentiableAt, zero_mul]

end PoleDisc

/-- Congruence for `∂̄` of chart representatives of functions agreeing on an open set. -/
theorem localDbar_comp_symm_congr {G₁ G₂ : M → ℂ} {V : Set M} (hV : IsOpen V)
    (hG : ∀ q ∈ V, G₁ q = G₂ q) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hzV : (S.chart i).symm z ∈ V) :
    localDbar (G₁ ∘ (S.chart i).symm) z = localDbar (G₂ ∘ (S.chart i).symm) z := by
  refine localDbar_congr ?_
  filter_upwards [((S.chart i).continuousAt_symm hz).preimage_mem_nhds (hV.mem_nhds hzV)]
    with w hw
  exact hG _ hw

/-! ### The chart computation at one pole -/

namespace PoleDisc

variable {η : MeroDiff S} {F : M → ℂ} {U : Set M} {p : M} (D : PoleDisc η F U p)

/-- **The cutoff integral at a pole**:
`∫ ∂̄(b_p F) · η_p = −π (r_p F(p) + s_p (F ∘ φ_p⁻¹)′(c_p))` in the canonical chart. -/
theorem integral_chart (hp : p ∈ η.poles) :
    ∫ z in (S.chart (atlasChartIdx S p)).target,
      localDbar ((fun q => (D.bumpM q : ℂ) * F q) ∘ (S.chart (atlasChartIdx S p)).symm) z *
        η.coeff (atlasChartIdx S p) z =
      -(Real.pi : ℂ) * (η.res p * F p +
        η.dbl p * deriv (F ∘ (S.chart (atlasChartIdx S p)).symm) (ctr S p)) := by
  set j := atlasChartIdx S p
  set c := ctr S p
  set f := F ∘ (S.chart j).symm
  set Ω₀ : Opens ℂ := ⟨Metric.ball c (2 * D.R), Metric.isOpen_ball⟩
  have hbsub : tsupport D.bump ⊆ Metric.closedBall c D.R := by
    have h : D.bump = ⇑D.bumpF := rfl
    rw [h, D.bumpF.tsupport_eq]
    exact subset_rfl
  let χ : 𝓓(Ω₀, ℂ) :=
    { toFun := fun z => (D.bump z : ℂ)
      contDiff' := ofRealCLM.contDiff.comp D.contDiff_bump
      hasCompactSupport' :=
        HasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) D.bumpF.hasCompactSupport ofReal_zero
      tsupport_subset' := (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero D.bump).trans
        (hbsub.trans D.closedBall_sub_ball) }
  have hχ : ∀ z, χ z = (D.bump z : ℂ) := fun _ => rfl
  have hcΩ : c ∈ (Ω₀ : Set ℂ) := Metric.mem_ball_self (by linarith [D.R_pos])
  have hχ1 : ∀ᶠ z in 𝓝 c, χ z = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds c (half_pos D.R_pos)] with z hz
    rw [hχ, D.bump_eq_one hz, ofReal_one]
  have hf : AnalyticOnNhd ℂ f Ω₀ := fun w hw => D.F_an hp w hw
  have hG : AnalyticOnNhd ℂ D.G Ω₀ := fun w hw => D.G_an w hw
  have hmain := integral_localDbar_mul_principal χ hcΩ hχ1 hf hG (η.dbl p) (η.res p)
  have hfc : f c = F p := by
    change F ((S.chart j).symm (S.chart j p)) = F p
    rw [(S.chart j).left_inv (mem_atlasChartIdx S p)]
  rw [hfc] at hmain
  rw [← hmain]
  -- compare the integrands
  have hloc : ∀ z ∈ (S.chart j).target,
      localDbar ((fun q => (D.bumpM q : ℂ) * F q) ∘ (S.chart j).symm) z =
        localDbar (fun w => χ w * f w) z := by
    intro z hz
    refine localDbar_congr ?_
    filter_upwards [(S.chart j).open_target.mem_nhds hz] with w hw
    simp only [Function.comp_apply, hχ, f]
    rw [PoleDisc.bumpM, chartPull_symm hw]
  have hχd : ∀ z, z ∉ Metric.closedBall c D.R → localDbar (fun w => χ w * f w) z = 0 := by
    intro z hz
    refine localDbar_eq_zero_of_eventuallyEq_const (c := 0) ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    rw [hχ, D.bump_eq_zero hw, ofReal_zero, zero_mul]
  have hca : localDbar (fun w => χ w * f w) c = 0 := by
    refine localDbar_eq_zero_of_holo ?_
    have hev : (fun w => χ w * f w) =ᶠ[𝓝 c] f := by
      filter_upwards [hχ1] with w hw
      rw [hw, one_mul]
    exact ((hf c hcΩ).differentiableAt).congr_of_eventuallyEq hev
  have hR : ∫ z, localDbar (fun w => χ w * f w) z *
      (η.dbl p * ((z - c) ^ 2)⁻¹ + η.res p * (z - c)⁻¹ + D.G z) =
      ∫ z in (S.chart j).target, localDbar (fun w => χ w * f w) z *
        (η.dbl p * ((z - c) ^ 2)⁻¹ + η.res p * (z - c)⁻¹ + D.G z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hχd z fun h => hz (D.closedBall_sub_target h), zero_mul]).symm
  rw [hR]
  refine setIntegral_congr_fun (S.chart j).open_target.measurableSet fun z hz => ?_
  rw [hloc z hz]
  by_cases hzb : z ∈ Metric.ball c (2 * D.R)
  · by_cases hzc : z = c
    · rw [hzc, hca, zero_mul, zero_mul]
    · rw [D.expand hp z hzb hzc]
  · rw [hχd z fun h => hzb (D.closedBall_sub_ball h), zero_mul, zero_mul]

end PoleDisc

/-! ### The residue pairing -/

/-- **The residue pairing** (polygon-free): for `F` smooth in every chart and holomorphic near the
poles of `η`, `∫_M ∂̄F ∧ η = −π Σ_p (r_p F(p) + s_p (F ∘ φ_p⁻¹)′(c_p))`. -/
theorem sum_integral_dbar_mul_meroDiff [CompactSpace M] (P : SmoothChartPartition S)
    (η : MeroDiff S) {F : M → ℂ} (hF : ChartSmoothC S F)
    (hFhol : ∀ p ∈ η.poles, AnalyticAt ℂ (F ∘ (S.chart (atlasChartIdx S p)).symm) (ctr S p)) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
        (localDbar (F ∘ (S.chart i).symm) z * η.coeff i z) =
      -(Real.pi : ℂ) * ∑ p ∈ η.poles, (η.res p * F p +
        η.dbl p * deriv (F ∘ (S.chart (atlasChartIdx S p)).symm) (ctr S p)) := by
  classical
  letI := S.fintype
  obtain ⟨U, hU, hdisj⟩ := (η.poles.finite_toSet).t2_separation
  let D : ∀ p, PoleDisc η F (U p) p := fun p =>
    (exists_poleDisc η hFhol p ((hU p).2.mem_nhds (hU p).1)).some
  set Pl := η.poles
  set ρ : S.ι → M → ℝ := fun k => P.toPartitionOfUnity k
  set N : Set M := ⋃ p ∈ Pl, (D p).Nset
  have hNopen : IsOpen N := isOpen_biUnion fun p _ => (D p).isOpen_Nset
  have hPN : ∀ p ∈ Pl, p ∈ N := fun p hp => mem_biUnion hp (D p).mem_Nset
  -- other bumps vanish on `N_p`
  have hother : ∀ p ∈ Pl, ∀ p' ∈ Pl, p' ≠ p → ∀ q ∈ (D p).Nset, (D p').bumpM q = 0 := by
    intro p hp p' hp' hne q hq
    refine (D p').bumpM_eq_zero fun hK => ?_
    have h1 : q ∈ U p := (D p).Dset_sub_U ((D p).Nset_sub_Dset hq)
    have h2 : q ∈ U p' := (D p').Dset_sub_U ((D p').Kset_sub_Dset hK)
    exact (Set.disjoint_left.1 (hdisj hp hp' hne.symm)) h1 h2
  set bF : M → M → ℂ := fun p q => ((D p).bumpM q : ℂ) * F q
  set Φ : M → ℂ := fun q => F q - ∑ p ∈ Pl, bF p q
  -- `Φ = 0` on `N`, so its support avoids the poles
  have hΦN : ∀ q ∈ N, Φ q = 0 := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
    simp only [Φ, bF]
    rw [← Finset.add_sum_erase Pl _ hp, (D p).bumpM_eq_one hqp,
      Finset.sum_eq_zero fun p' hp' => by
        rw [hother p hp p' (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp') q hqp,
          ofReal_zero, zero_mul]]
    simp
  have hW : IsOpen ((↑Pl : Set M)ᶜ) := Pl.finite_toSet.isClosed.isOpen_compl
  have hΦs : tsupport Φ ⊆ (↑Pl : Set M)ᶜ := by
    intro q hq hqP
    have hev : Φ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hNopen.mem_nhds (hPN q hqP)] with x hx
      exact hΦN x hx
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hq
  have hbFs : ∀ p, ChartSmoothC S (bF p) := fun p =>
    (chartSmoothC_ofReal (D p).chartSmooth_bumpM).mul hF
  have hΦsm : ChartSmoothC S Φ := hF.sub (fun i => ContDiffOn.sum fun p _ => hbFs p i)
  have hStokes := sum_integral_dbar_mul_eq_zero_of_holOn P hΦsm hW hΦs η.holOn
  -- vanishing on `N`
  have hv0 : ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ N →
      localDbar (F ∘ (S.chart i).symm) z = 0 := by
    intro i z hz hzN
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hzN
    exact (D p).localDbar_F_eq_zero hF hp hz ((D p).Nset_sub_Dset hqp)
  have hv1 : ∀ p ∈ Pl, ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ N →
      localDbar (bF p ∘ (S.chart i).symm) z = 0 := by
    intro p hp i z hz hzN
    obtain ⟨p', hp', hqp'⟩ := mem_iUnion₂.1 hzN
    by_cases hpp : p' = p
    · subst hpp
      rw [localDbar_comp_symm_congr (G₂ := F) (D p').isOpen_Nset (fun q hq => by
        simp only [bF]; rw [(D p').bumpM_eq_one hq, ofReal_one, one_mul]) hz hqp']
      exact (D p').localDbar_F_eq_zero hF hp' hz ((D p').Nset_sub_Dset hqp')
    · rw [localDbar_comp_symm_congr (G₂ := fun _ => 0) (D p').isOpen_Nset (fun q hq => by
        simp only [bF]; rw [hother p' hp' p hp (Ne.symm hpp) q hq, ofReal_zero, zero_mul])
        hz hqp']
      exact localDbar_eq_zero_of_eventuallyEq_const (c := 0) (Eventually.of_forall fun _ => rfl)
  have hNc : IsClosed Nᶜ := hNopen.isClosed_compl
  have hNW : Nᶜ ⊆ (↑Pl : Set M)ᶜ := fun q hq hqP => hq (hPN q hqP)
  have hηc : ∀ i, ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∈ (↑Pl : Set M)ᶜ →
      ContinuousAt (η.coeff i) z := fun i z hz hw => (η.holOn.analytic i z hz hw).continuousAt
  have hρc : ∀ k l, ContinuousOn (fun z => ((ρ k ((S.chart l).symm z) : ℝ) : ℂ))
      (S.chart l).target := fun k l =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity k).continuous.comp_continuousOn (S.chart l).continuousOn_symm)
  have hρ0 : ∀ k, ∀ z ∈ (S.chart k).target, (S.chart k).symm z ∉ tsupport (ρ k) →
      ((ρ k ((S.chart k).symm z) : ℝ) : ℂ) = 0 := fun k z _ hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, ofReal_zero]
  have hC : ∀ k, IsCompact (tsupport (ρ k)) := fun k => (isClosed_tsupport _).isCompact
  -- integrability of the pieces
  have hintF : ∀ i, IntegrableOn (fun z => ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (F ∘ (S.chart i).symm) z * η.coeff i z)) (S.chart i).target := by
    intro i
    refine integrableOn_target_of_vanishC i ?_ (hC i) (P.subordinate i) fun z hz hzC => by
      rw [hρ0 i z hz hzC, zero_mul]
    have := continuousOn_mul_of_vanish hNc hNW ((hρc i i).mul (hF.continuousOn_localDbar i))
      (fun z hz h0 => by
        simp only [Pi.mul_apply]
        rw [hv0 i z hz (not_not.1 h0), mul_zero]) (hηc i)
    refine this.congr fun z _ => ?_
    simp only [Pi.mul_apply]
    ring
  have hcontB : ∀ p ∈ Pl, ∀ i, ContinuousOn (fun z => localDbar (bF p ∘ (S.chart i).symm) z *
      η.coeff i z) (S.chart i).target := fun p hp i =>
    continuousOn_mul_of_vanish hNc hNW ((hbFs p).continuousOn_localDbar i)
      (fun z hz h0 => hv1 p hp i z hz (not_not.1 h0)) (hηc i)
  have hintB : ∀ p ∈ Pl, ∀ i, IntegrableOn (fun z => ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (bF p ∘ (S.chart i).symm) z * η.coeff i z)) (S.chart i).target := by
    intro p hp i
    exact integrableOn_target_of_vanishC i ((hρc i i).mul (hcontB p hp i)) (hC i)
      (P.subordinate i) fun z hz hzC => by rw [hρ0 i z hz hzC, zero_mul]
  -- split the Stokes identity
  have hsplit : ∀ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (Φ ∘ (S.chart i).symm) z * η.coeff i z) =
      (∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
        (localDbar (F ∘ (S.chart i).symm) z * η.coeff i z)) -
      ∑ p ∈ Pl, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
        (localDbar (bF p ∘ (S.chart i).symm) z * η.coeff i z) := by
    intro i
    rw [← integral_finset_sum _ fun p hp => hintB p hp i,
      ← integral_sub (hintF i) (integrable_finset_sum _ fun p hp => hintB p hp i)]
    refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => ?_
    have hd : localDbar (Φ ∘ (S.chart i).symm) z = localDbar (F ∘ (S.chart i).symm) z -
        ∑ p ∈ Pl, localDbar (bF p ∘ (S.chart i).symm) z := by
      rw [show Φ ∘ (S.chart i).symm = fun w => (F ∘ (S.chart i).symm) w -
          ∑ p ∈ Pl, (bF p ∘ (S.chart i).symm) w from rfl,
        localDbar_sub (hF.differentiableAt hz)
          (DifferentiableAt.fun_sum fun p _ => (hbFs p).differentiableAt hz),
        localDbar_finset_sum _ fun p _ => (hbFs p).differentiableAt hz]
    simp only [hd, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub]
  -- localise each cutoff term
  have hlocal : ∀ p ∈ Pl, ∑ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (bF p ∘ (S.chart i).symm) z * η.coeff i z) =
      -(Real.pi : ℂ) * (η.res p * F p +
        η.dbl p * deriv (F ∘ (S.chart (atlasChartIdx S p)).symm) (ctr S p)) := by
    intro p hp
    rw [← (D p).integral_chart hp]
    refine sum_partition_integral_eq_chart P.toChartPartition
      (fun i z => localDbar (bF p ∘ (S.chart i).symm) z * η.coeff i z) ?_ (hcontB p hp)
      (atlasChartIdx S p) (D p).isCompact_Kset (D p).Kset_sub_source ?_
    · intro i j z hz
      simp only
      rw [localDbar_comp_symm_transition (hbFs p) hz]
      by_cases hzN : (S.chart i).symm z ∈ N
      · have hzt : transition S.chart i j z ∈ (S.chart j).target :=
          ((transition S.chart i j).map_source hz).1
        have hp' : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
          (S.chart j).left_inv hz.2
        rw [hv1 p hp j _ hzt (hp' ▸ hzN)]
        ring
      · rw [η.holOn.cocycle i j z hz fun hP => hzN (hPN _ hP), Complex.normSq_eq_conj_mul_self]
        ring
    · intro i z hz hK
      show localDbar (bF p ∘ (S.chart i).symm) z * η.coeff i z = 0
      rw [localDbar_comp_symm_congr (G₂ := fun _ => 0)
        ((D p).isCompact_Kset.isClosed.isOpen_compl) (fun q hq => by
          simp only [bF]; rw [(D p).bumpM_eq_zero hq, ofReal_zero, zero_mul]) hz hK,
        localDbar_eq_zero_of_eventuallyEq_const (f := (fun _ : M => (0 : ℂ)) ∘ (S.chart i).symm)
          (c := 0) (Eventually.of_forall fun _ => rfl),
        zero_mul]
  have hsum := hStokes
  change ∑ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (Φ ∘ (S.chart i).symm) z * η.coeff i z) = 0 at hsum
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib, Finset.sum_comm,
    sub_eq_zero, Finset.sum_congr rfl hlocal] at hsum
  change ∑ i, ∫ z in (S.chart i).target, ((ρ i ((S.chart i).symm z) : ℝ) : ℂ) *
      (localDbar (F ∘ (S.chart i).symm) z * η.coeff i z) = _
  rw [hsum, Finset.mul_sum]

/-- **(R1) The residue theorem**: the residues of a meromorphic differential (poles of order
`≤ 2`) on a compact surface sum to zero. -/
theorem sum_res_eq_zero [CompactSpace M] (η : MeroDiff S) :
    ∑ p ∈ η.poles, η.res p = 0 := by
  obtain ⟨P⟩ := exists_smoothChartPartition S
  have h := sum_integral_dbar_mul_meroDiff P η (chartSmoothC_const (1 : ℂ))
    fun p _ => analyticAt_const
  have h0 : ∀ i, ∀ z, localDbar ((fun _ : M => (1 : ℂ)) ∘ (S.chart i).symm) z = 0 := fun i z =>
    localDbar_eq_zero_of_eventuallyEq_const (c := 1) (Eventually.of_forall fun _ => rfl)
  simp only [h0, zero_mul, mul_zero, integral_zero, Finset.sum_const_zero] at h
  have hd : ∀ p, deriv ((fun _ : M => (1 : ℂ)) ∘ (S.chart (atlasChartIdx S p)).symm)
      (ctr S p) = 0 := fun p => by
    rw [show ((fun _ : M => (1 : ℂ)) ∘ (S.chart (atlasChartIdx S p)).symm) = fun _ => 1 from rfl]
    exact deriv_const _ _
  simp only [hd, mul_zero, add_zero, mul_one] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  exact (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.2 hπ)

end ArithCoh.Theta.Reciprocity
