import FaltingsDeltaXSigmaSpec
import RequestProject.Theta.Surface.FaltingsLambdaXSigmaSquare

/-! # Theorem 1 on `X_σ` with `G = G_A` (in particular `G_{μ_Ar}`): existence and uniqueness

* `xSigmaGreen_pole_frame`: the pole expansion `log G_A(p, z⁻¹ w) = log |w − z(p)| + s(w)` in
  **every** frame chart (the proof of `xSigmaGreen_pole`, which is stated for partition charts);
* `xSigmaGreen_resNorm_pos`: the residue metric `‖dz‖_{G_A}(p)` in MDol's chart
  `complexFibreRRChartAt p` is positive;
* **`xSigmaGreenInsertionData`**: the insertion data of `λ(RΓ(X_σ, O(D)))` with the canonical
  admissible metrics of `G_A`;
* **`xSigmaGreen_exists_system`** (Theorem 1, existence: every insertion isomorphism an isometry,
  any prescribed metric on `λ(O)`), **`xSigmaGreen_system_unique`** (uniqueness up to one scalar),
  and the `μ_Ar` instances `xSigmaArakelov_exists_system`, `xSigmaArakelov_system_unique`.

Hypotheses: `g ≥ 1` (the residue relation is proved through a nonzero holomorphic form), connected
`X_σ`. No claim of Faltings is assumed. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Noether

local instance faltingsLambdaGreenTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

section Generic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-- **The pole expansion of `G_A` in any frame chart.** -/
theorem xSigmaGreen_pole_frame (p : ComplexRationalPoint C σ)
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (hp : p ∈ (complexFibreLineFrameChart C σ hSmooth O i).source) :
    ∃ s : ℂ → ℝ, ContDiffAt ℝ ∞ s (complexFibreLineFrameChart C σ hSmooth O i p) ∧
      ∀ᶠ w in 𝓝[≠] (complexFibreLineFrameChart C σ hSmooth O i p),
        Real.log (GA p ((complexFibreLineFrameChart C σ hSmooth O i).symm w)) =
          Real.log ‖w - complexFibreLineFrameChart C σ hSmooth O i p‖ + s w := by
  set φ := complexFibreLineFrameChart C σ hSmooth O i
  set ψ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  set T := φ.symm.trans ψ
  set w₀ := φ p
  have hpψ : p ∈ ψ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  have hw₀t : w₀ ∈ φ.target := φ.map_source hp
  have hw₀T : w₀ ∈ T.source := by
    refine ⟨hw₀t, ?_⟩
    change φ.symm (φ p) ∈ ψ.source
    rw [φ.left_inv hp]; exact hpψ
  have hTw₀ : T w₀ = ψ p := by
    change ψ (φ.symm (φ p)) = ψ p
    rw [φ.left_inv hp]
  obtain ⟨hTa, hTsa⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C σ hSmooth O
    i (complexFibreCanonicalUnitFrameChart C σ p)
  have hTd : HasDerivAt T (deriv T w₀) w₀ := (hTa w₀ hw₀T).differentiableAt.hasDerivAt
  have hT0 : deriv T w₀ ≠ 0 := by
    have hTt : T w₀ ∈ T.target := T.map_source hw₀T
    have hSd : HasDerivAt T.symm (deriv T.symm (T w₀)) (T w₀) :=
      (hTsa _ hTt).differentiableAt.hasDerivAt
    have hcomp := hSd.comp w₀ hTd
    have hid : HasDerivAt (T.symm ∘ T) 1 w₀ := by
      refine (hasDerivAt_id w₀).congr_of_eventuallyEq ?_
      filter_upwards [T.open_source.mem_nhds hw₀T] with w hw
      exact T.left_inv hw
    have := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at this; exact zero_ne_one this
  set q := dslope T w₀
  have hqa : AnalyticAt ℂ q w₀ := by
    have hd : DifferentiableOn ℂ q T.source :=
      (Complex.differentiableOn_dslope (T.open_source.mem_nhds hw₀T)).2
        hTa.differentiableOn
    exact hd.analyticAt (T.open_source.mem_nhds hw₀T)
  have hq0 : q w₀ ≠ 0 := by
    change dslope T w₀ w₀ ≠ 0
    rw [dslope_same]; exact hT0
  set R := complexFibreLogRegularPart C σ hSmooth P A hConnected p
  have hRc : ContDiffAt ℝ ∞ (fun w => (R.val (φ.symm w)).re) w₀ := by
    have h1 : ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth R.val i.center) w₀ :=
      complexFibreScalarInChart_contDiffAt C σ hSmooth R.val i.center w₀ R.property hw₀t.1
    exact (Complex.reCLM.contDiff.contDiffAt).comp w₀ h1
  refine ⟨fun w => Real.log ‖q w‖ - (R.val (φ.symm w)).re,
    (contDiffAt_log_norm_of_analyticAt hqa hq0).sub hRc, ?_⟩
  have hTc : Tendsto T (𝓝 w₀) (𝓝 (ψ p)) := by
    have := (hTd.continuousAt).tendsto; rwa [hTw₀] at this
  have hG := hTc.eventually (complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A
    hConnected p)
  have hqne : ∀ᶠ w in 𝓝 w₀, q w ≠ 0 := hqa.continuousAt.eventually_ne hq0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds hqne,
    nhdsWithin_le_nhds (T.open_source.mem_nhds hw₀T)] with w hww hwG hwq hwT
  change w ≠ w₀ at hww
  have hψφ : ψ.symm (T w) = φ.symm w := ψ.left_inv hwT.2
  have hsub : T w - ψ p = (w - w₀) * q w := by
    rw [← hTw₀, ← sub_smul_dslope T w₀ w, smul_eq_mul]
  rw [hψφ] at hwG
  change Real.log (GA p (φ.symm w)) = _
  rw [hwG]
  change Real.log (‖T w - ψ p‖ * Real.exp (-(R.val (φ.symm w)).re)) = _
  rw [hsub, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hww))
      (norm_ne_zero_iff.2 hwq)) (Real.exp_pos _).ne',
    Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hww)) (norm_ne_zero_iff.2 hwq), Real.log_exp]
  ring

theorem xSigmaGreen_pos' : ∀ p q : ComplexRationalPoint C σ, q ≠ p → 0 < GA p q :=
  fun p q hqp => complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q hqp

theorem xSigmaGreen_symm : ∀ p q : ComplexRationalPoint C σ, GA p q = GA q p :=
  fun p q => complexFibreMultiplicativeGreen_reciprocity C σ hSmooth P A hConnected p q

/-- **The residue metric of `G_A` in MDol's chart at `p` is positive.** -/
theorem xSigmaGreen_resNorm_pos (p : ComplexRationalPoint C σ) :
    0 < xSigmaResNorm (hSmooth := hSmooth) (GA) p := by
  set i := complexFibreRRChartAt (hSmooth := hSmooth) p
  set φ := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φ.source := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  obtain ⟨s, hs, hev⟩ := xSigmaGreen_pole_frame C σ hSmooth P A hConnected p i hp
  have hlim : Tendsto (fun w => ‖w - φ p‖ / GA p (φ.symm w)) (𝓝[≠] (φ p))
      (𝓝 (Real.exp (-s (φ p)))) := by
    have hc : Tendsto (fun w => Real.exp (-s w)) (𝓝[≠] (φ p)) (𝓝 (Real.exp (-s (φ p)))) :=
      ((Real.continuous_exp.continuousAt.comp hs.continuousAt.neg).tendsto).mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source hp))] with w hw hww hwt
    have hne : φ.symm w ≠ p := by
      intro h
      apply hww
      rw [← h, φ.right_inv hwt]
      rfl
    have hGpos := xSigmaGreen_pos' C σ hSmooth P A hConnected p _ hne
    have hn : 0 < ‖w - φ p‖ := norm_pos_iff.2 (sub_ne_zero.2 hww)
    have hG' : GA p (φ.symm w) = ‖w - φ p‖ * Real.exp (s w) := by
      rw [← Real.exp_log hGpos, hw, Real.exp_add, Real.exp_log hn]
    rw [hG', Real.exp_neg]
    field_simp
  have : xSigmaResNorm (hSmooth := hSmooth) (GA) p = Real.exp (-s (φ p)) := hlim.limUnder_eq
  rw [this]
  exact Real.exp_pos _

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- **The insertion data of Theorem 1 on `X_σ` for `G_A`.** -/
def xSigmaGreenInsertionData :
    InsertionData (ComplexRationalPoint C σ) (ComplexFibreLineFrameChartIndex C σ O → ℂ → ℂ)
      (ComplexFibreLineFrameChartIndex C σ O → ℂ → ℂ) :=
  xSigmaInsertionData C σ hSmooth (GA) (xSigmaGreen_pos' C σ hSmooth P A hConnected)
    (xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected)

/-- **Theorem 1 on `X_σ`, existence** (`G = G_A`, `g ≥ 1`): a system of metrics on all
`λ(RΓ(X_σ, O(D)))` for which every insertion isomorphism is an isometry, with any prescribed
positive metric `c` on `λ(RΓ(X_σ, O))`. -/
theorem xSigmaGreen_exists_system (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) {c : ℝ}
    (hc : 0 < c) :
    ∃ ν : ComplexFibreAnalyticDivisor C σ → ℝ,
      (xSigmaGreenInsertionData C σ hSmooth P A hConnected).IsSystem ν ∧ ν 0 = c :=
  xSigma_exists_system (GA) (xSigmaGreen_pos' C σ hSmooth P A hConnected)
    (xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected)
    (xSigmaGreen_symm C σ hSmooth P A hConnected) hg hc

/-- **Theorem 1 on `X_σ`, uniqueness**: two systems differ by one common positive scalar; a
system is determined by its value on `λ(O)`. -/
theorem xSigmaGreen_system_unique {ν ν' : ComplexFibreAnalyticDivisor C σ → ℝ}
    (hν : (xSigmaGreenInsertionData C σ hSmooth P A hConnected).IsSystem ν)
    (hν' : (xSigmaGreenInsertionData C σ hSmooth P A hConnected).IsSystem ν') :
    ∃ c : ℝ, 0 < c ∧ ∀ D, ν' D = c * ν D :=
  hν.unique hν'

end Generic

section MuAr

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

/-- **Theorem 1 on `X_σ` at `G = G_{μ_Ar}`, existence.** -/
theorem xSigmaArakelov_exists_system {c : ℝ} (hc : 0 < c) :
    ∃ ν : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve σ → ℝ,
      (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
        (arakelovMuAr C σ hSmooth hGI hg) hConnected).IsSystem ν ∧ ν 0 = c :=
  xSigmaGreen_exists_system _ σ hSmooth P _ hConnected hg hc

/-- **Theorem 1 on `X_σ` at `G = G_{μ_Ar}`, uniqueness.** -/
theorem xSigmaArakelov_system_unique
    {ν ν' : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve σ → ℝ}
    (hν : (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
      (arakelovMuAr C σ hSmooth hGI hg) hConnected).IsSystem ν)
    (hν' : (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
      (arakelovMuAr C σ hSmooth hGI hg) hConnected).IsSystem ν') :
    ∃ c : ℝ, 0 < c ∧ ∀ D, ν' D = c * ν D :=
  hν.unique hν'

end MuAr

end ArithCoh.Faltings.Noether
