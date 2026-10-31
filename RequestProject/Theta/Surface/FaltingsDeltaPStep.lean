module

public import RequestProject.Theta.Surface.FaltingsDeltaQStep

/-!
# D04 cut, the `P`-step: Faltings' ratio does not depend on the `P_k`

Faltings p.402, with the `Q`-step (`thetaGreen_Q_const`) already done:
`‖θ‖(ΣP − Q) = t(P) · Π_j G(P_j, Q)` for `Q ∉ {P_j}`. Letting `Q → P_k`,

  `t(P) · Π_{j≠k} G(P_j, P_k) = det(Y)^{1/4} e^{−π ᵗIm e′ Y⁻¹ Im e′} · |ζ(P_k)| · ‖dz‖_G(P_k)`,

where `e′` lifts `Σ_{j≠k} AJ(P_j) + κ` (a point of `Θ`) and `ζ = Σ_j ∂_jθ(e′) ω_j` is a holomorphic
form that depends only on the `P_j`, `j ≠ k` (`limit_at_point`). By Riemann's theorem `ζ` vanishes at
the `P_l`, `l ≠ k` (`zetaForm_vanish`), so by Cramer's rule `ζ = λ · det(ω_a(P_l))_{P_k ↦ ·}` with
`λ` independent of `P_k` (`zeta_eq_smul_det`). Hence the ratio
`‖θ‖(ΣP − Q) Π_{j<l} G(P_j, P_l) / (‖det ω_a(P_l)‖ Π_l ‖dz‖_G(P_l) Π_j G(P_j, Q))` does not change when
one `P_k` is moved (`faltingsRatio_update`). No Laplacian in the `P_k` is needed.

`‖dz‖_G(p)` (`resNorm`) is the residue norm of the chart coordinate at `p`:
`lim_{w → z(p)} |w − z(p)| / G(p, z⁻¹ w)` (Arakelov's metric on `Ω¹` for `G = G_{μ_Ar}`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- Evaluation of a holomorphic form at `p`, in the chosen chart at `p`. -/
def evalForm (p : M) : holForms S →ₗ[ℂ] ℂ where
  toFun f := f.1 (atlasChartIdx S p) (S.chart (atlasChartIdx S p) p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The residue norm** `‖dz‖_G(p) = lim_{w → z(p)} |w − z(p)| / G(p, z⁻¹ w)` of the chosen chart
coordinate `z` at `p`. -/
def resNorm (G : M → M → ℝ) (p : M) : ℝ :=
  limUnder (𝓝[≠] (S.chart (atlasChartIdx S p) p)) fun w =>
    ‖w - S.chart (atlasChartIdx S p) p‖ / G p ((S.chart (atlasChartIdx S p)).symm w)

/-- **`‖det ω_a(P_l)‖`** for the basis `ω'` and the residue metric of `G`:
`|det (ω'_a(P_l))_{a,l}| · Π_l ‖dz‖_G(P_l)` (each coefficient in the chosen chart at `P_l`). -/
def detNormG (ω' : Module.Basis (Fin (genus S)) ℂ (holForms S)) (G : M → M → ℝ)
    (P : Fin (genus S) → M) : ℝ :=
  ‖(Matrix.of fun a l => evalForm (S := S) (P l) (ω' a)).det‖ *
    ∏ l, resNorm (S := S) G (P l)

/-- `Π_{j<k} G(P_j, P_k)`. -/
def pairProd {n : ℕ} (G : M → M → ℝ) (P : Fin n → M) : ℝ :=
  ∏ j, ∏ l ∈ Finset.Ioi j, G (P j) (P l)

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- Off the pole, `G(p, ·)` is continuous in a chart. -/
theorem ThetaGreenKernel.continuousAt_chart {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) (hzp : (S.chart i).symm z ≠ p) :
    ContinuousAt (fun w => G p ((S.chart i).symm w)) z := by
  have hne : ∀ᶠ w in 𝓝 z, (S.chart i).symm w ≠ p :=
    ((S.chart i).continuousAt_symm hz).eventually (isOpen_compl_singleton.mem_nhds hzp)
  have hc : ContinuousAt (fun w => Real.exp (Real.log (G p ((S.chart i).symm w)))) z :=
    Real.continuous_exp.continuousAt.comp (hG.smooth p i z hz hzp).continuousAt
  refine hc.congr ?_
  filter_upwards [hne] with w hw
  exact Real.exp_log (hG.pos _ _ hw)

/-- The pole expansion gives the residue norm. -/
theorem ThetaGreenKernel.tendsto_ratio {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    (i : S.ι) (hp : p ∈ (S.chart i).source) {s : ℂ → ℝ} (hs : ContDiffAt ℝ ∞ s (S.chart i p))
    (hspole : ∀ᶠ w in 𝓝[≠] (S.chart i p),
      Real.log (G p ((S.chart i).symm w)) = Real.log ‖w - S.chart i p‖ + s w) :
    Tendsto (fun w => G p ((S.chart i).symm w) / ‖w - S.chart i p‖) (𝓝[≠] (S.chart i p))
      (𝓝 (Real.exp (s (S.chart i p)))) := by
  have ht : S.chart i p ∈ (S.chart i).target := (S.chart i).map_source hp
  have hc : Tendsto (fun w => Real.exp (s w)) (𝓝[≠] (S.chart i p))
      (𝓝 (Real.exp (s (S.chart i p)))) :=
    (Real.continuous_exp.continuousAt.comp hs.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [hspole, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((S.chart i).open_target.mem_nhds ht)] with w hw hww hwt
  change w ≠ S.chart i p at hww
  have hwp : (S.chart i).symm w ≠ p := by
    intro hh; apply hww; rw [← hh, (S.chart i).right_inv hwt]
  have hpos := hG.pos _ _ hwp
  have hn : ‖w - S.chart i p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hww)
  rw [← Real.exp_log hpos, hw, Real.exp_add, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hn.symm)]
  field_simp

/-- **The residue norm from the pole expansion**: `‖dz‖_G(p) = e^{−s(z(p))}`. -/
theorem ThetaGreenKernel.resNorm_eq {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M)
    {s : ℂ → ℝ} (hs : ContDiffAt ℝ ∞ s (S.chart (atlasChartIdx S p) p))
    (hspole : ∀ᶠ w in 𝓝[≠] (S.chart (atlasChartIdx S p) p),
      Real.log (G p ((S.chart (atlasChartIdx S p)).symm w)) =
        Real.log ‖w - S.chart (atlasChartIdx S p) p‖ + s w) :
    resNorm (S := S) G p = Real.exp (-s (S.chart (atlasChartIdx S p) p)) := by
  have h := hG.tendsto_ratio p _ (mem_atlasChartIdx S p) hs hspole
  have h2 := h.inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h2
  refine Filter.Tendsto.limUnder_eq (h2.congr' ?_)
  filter_upwards with w
  simp [inv_div]

theorem ThetaGreenKernel.resNorm_pos {G : M → M → ℝ} (hG : ThetaGreenKernel m G) (p : M) :
    0 < resNorm (S := S) G p := by
  obtain ⟨s, hs, hspole⟩ := hG.pole p _ (mem_atlasChartIdx S p)
  rw [hG.resNorm_eq p hs hspole]
  exact Real.exp_pos _

/-- `ζ = Σ_j D(e_j) ω_j`, the holomorphic form with `ζ(z) = D(ω(z))`. -/
def zetaForm (m : NondegChainMarking S κ) (D : (κ → ℂ) →L[ℂ] ℂ) : holForms S :=
  ∑ j, D (fun j' => if j = j' then 1 else 0) • m.normalizedBasis j

theorem zetaForm_apply (m : NondegChainMarking S κ) (D : (κ → ℂ) →L[ℂ] ℂ) (i : S.ι) (z : ℂ) :
    (zetaForm m D).1 i z = D (fun j => (m.normalizedBasis j).1 i z) := by
  rw [show D (fun j => (m.normalizedBasis j).1 i z) =
    D.toLinearMap (fun j => (m.normalizedBasis j).1 i z) from rfl,
    LinearMap.pi_apply_eq_sum_univ]
  simp only [zetaForm, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.coe_coe]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem ajSum_update (m : NondegChainMarking S κ) (p₀ : M) {n : ℕ} (P : Fin n → M) (k : Fin n)
    (x : M) : m.ajSum p₀ (Function.update P k x) =
      m.ajSum p₀ P - m.abelJacobi p₀ (P k) + m.abelJacobi p₀ x := by
  unfold ajSum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => m.abelJacobi p₀ (Function.update P k x j))
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => m.abelJacobi p₀ (P j)) (Finset.mem_univ k)
  have h3 : ∑ j ∈ Finset.univ.erase k, m.abelJacobi p₀ (Function.update P k x j) =
      ∑ j ∈ Finset.univ.erase k, m.abelJacobi p₀ (P j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  rw [← h1, ← h2, h3]
  abel

end NondegChainMarking

end ArithCoh.Theta
