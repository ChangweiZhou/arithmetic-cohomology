module

public import RequestProject.Theta.Surface.ChainJacobian
public import RequestProject.Theta.Surface.MarkingExistenceLattice
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Steps for the constancy of `‖θ‖(ΣP − Q) / R(P, Q)` (D04 cut, follow-up 24)

* **`chartHarmonic_const`** (step (c)): on a compact connected surface, a function harmonic in
  every chart is constant (maximum principle, via Mathlib's `harmonic_is_realOfHolomorphic` and
  `re_eventually_eq_of_isLocalMax`).
* **`NondegChainMarking.formInner_normalizedBasis`** (Bergman normalisation): for the A-normalised
  basis `ω_j`, `⟨ω_j, ω_k⟩ = (Im Ω)_{jk}` (from (β)), so the Gram matrix is `Y` and the Bergman
  density of an orthonormal basis is the `Y⁻¹`-form on `(ω_j(z))_j`, the form appearing in the θ
  curvature pullback `laplacian_log_thetaNormJac_abelJacobi`.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter Metric InnerProductSpace
open scoped Topology ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- `u` is harmonic in every chart. -/
def ChartHarmonic (u : M → ℝ) : Prop :=
  ∀ i, ∀ z ∈ (S.chart i).target, HarmonicAt (u ∘ (S.chart i).symm) z

theorem ChartHarmonic.continuous {u : M → ℝ} (hu : ChartHarmonic (S := S) u) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨i, hp⟩ := S.cover p
  have hev : (u ∘ (S.chart i).symm) ∘ (S.chart i) =ᶠ[𝓝 p] u := by
    filter_upwards [(S.chart i).open_source.mem_nhds hp] with q hq
    simp [(S.chart i).left_inv hq]
  refine ContinuousAt.congr ?_ hev
  exact (hu i _ ((S.chart i).map_source hp)).1.continuousAt.comp ((S.chart i).continuousAt hp)

/-- **A chart-harmonic function on a compact connected surface is constant.** -/
theorem chartHarmonic_const [CompactSpace M] [PreconnectedSpace M] [Nonempty M] {u : M → ℝ}
    (hu : ChartHarmonic (S := S) u) : ∃ c, ∀ p, u p = c := by
  have hcont := hu.continuous
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨u q, fun p => ?_⟩
  set Z := {p | u p = u q}
  have hZc : IsClosed Z := isClosed_eq hcont continuous_const
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨i, hxi⟩ := S.cover x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
      ((S.chart i).map_source hxi)
    obtain ⟨F, hFa, hFeq⟩ := harmonic_is_realOfHolomorphic (f := u ∘ (S.chart i).symm)
      (z := S.chart i x) (R := r) fun w hw => hu i w (hball hw)
    have hcx : (S.chart i).symm (S.chart i x) = x := (S.chart i).left_inv hxi
    have hmax : ∀ z ∈ ball (S.chart i x) r, (F z).re ≤ (F (S.chart i x)).re := by
      intro z hz
      have e1 : (F z).re = (u ∘ (S.chart i).symm) z := hFeq hz
      have e2 : (F (S.chart i x)).re = (u ∘ (S.chart i).symm) (S.chart i x) :=
        hFeq (mem_ball_self hr)
      rw [e1, e2]
      simp only [Function.comp_apply, hcx]
      have : u x = u q := hx
      rw [this]
      exact hq (mem_univ _)
    have hev := re_eventually_eq_of_isLocalMax hr
      (fun z hz => (hFa z hz).differentiableAt) hmax
    have hev' : ∀ᶠ z in 𝓝 (S.chart i x), z ∈ ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x)) :=
      (isOpen_ball.eventually_mem (mem_ball_self hr)).and hev
    have h1 : (S.chart i) ⁻¹' {z | z ∈ ball (S.chart i x) r ∧
        cexp (F z) = cexp (F (S.chart i x))} ∈ 𝓝 x := (S.chart i).continuousAt hxi hev'
    filter_upwards [h1, (S.chart i).open_source.mem_nhds hxi] with y hy hys
    obtain ⟨hyb, hye⟩ := hy
    have hre : (F (S.chart i y)).re = (F (S.chart i x)).re := by
      have := congrArg (fun w => Real.log ‖w‖) hye
      simpa only [Complex.norm_exp, Real.log_exp] using this
    have e1 : (F (S.chart i y)).re = (u ∘ (S.chart i).symm) (S.chart i y) := hFeq hyb
    have e2 : (F (S.chart i x)).re = (u ∘ (S.chart i).symm) (S.chart i x) :=
      hFeq (mem_ball_self hr)
    rw [e1, e2] at hre
    simp only [Function.comp_apply, (S.chart i).left_inv hys, hcx] at hre
    change u y = u q
    rw [hre]
    exact hx
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨q, rfl⟩
  have : p ∈ Z := hZ ▸ mem_univ p
  exact this

/-! ### The Gram matrix of the A-normalised basis -/

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- **`⟨ω_j, ω_k⟩ = (Im Ω)_{jk}`** for the A-normalised basis of a non-degenerate chain marking
(every chart partition). -/
theorem NondegChainMarking.formInner_normalizedBasis [CompactSpace M] [T2Space M]
    (m : NondegChainMarking S κ) (P : ChartPartition S) (j k : κ) :
    formInner S P (m.normalizedBasis j) (m.normalizedBasis k) = ((m.periodMatrix j k).im : ℂ) := by
  obtain ⟨hA, hB⟩ := m.normalizedBasis_spec
  have hsymm := (ChainMarking.periodMatrix_spec S _ m.normalizedBasisExists).isSymm
  rw [m.inner_eq P]
  change (I / 2) * ∑ i, (m.toChainMarking.A i (m.normalizedBasis j) *
      conj (m.toChainMarking.B i (m.normalizedBasis k)) -
    m.toChainMarking.B i (m.normalizedBasis j) * conj (m.toChainMarking.A i (m.normalizedBasis k))) = _
  simp only [hA, ← hB, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq]
  rw [show m.periodMatrix k j = m.periodMatrix j k from hsymm.apply j k]
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

end ArithCoh.Theta
