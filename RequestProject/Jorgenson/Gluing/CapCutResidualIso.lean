module

public import RequestProject.Jorgenson.Gluing.CapCutResidual
public import RequestProject.Jorgenson.Gluing.GluingAssemblyResidual

/-!
# The capped cut residual, part 2: the exterior is independent of `L`; the uniform fibre gap

**The exterior input at one cap length gives it at all cap lengths** (`TraceIso`). Fix the
reference cut radius `r₀ ∈ (0, ¼)` and the reference plumbing parameter `refParam` with
`τ = r₀²/2`, fibre cut radii `ρ₁ = r₀/2`, `ρ₂ = r₀`; then the matched cut radii of the committed
exterior transfer are `ρ₂ = r₀` and `|τ|/ρ₁ = r₀`. For every cap length `L` with
`√2 capRadius L < r₀`, the committed smooth exterior transfer
(`ExteriorTransfer.exteriorSmoothTransfer`) gives a trace-intertwining isometry
`TraceIso (nsOutside τ) (matchedCapOutside L) (extU τ)` (`OutsideTransfer.traceIso`), with
**the same `U = extU τ` for every `L`**. Composing the one at `L₀` (inverted) with the one at `L`
transports the exterior coercivity from `L₀` to `L` (`ExtCoercive.of_traceIso`), with the same
`D` and `c₀`.

* `ExtCoercive G D c₀`: `c₀ (m(v) + ‖γ v‖²) ≤ q(v) + D(γ v)` for all `v`;
  `ExtCoercive.of_traceIso` (any `U`, with `D ∘ U` on the source);
* **`matchedCapOutside_ext_transport`**: `ExtCoercive (X°_cap(L₀, r₀)) D c₀ →
  ExtCoercive (X°_cap(L, r₀)) D c₀` for all `L` with `√2 capRadius L < r₀`;
* **`capCutResidual_of_ext`**: with `D = nsHalfD`, the exterior coercivity at **one** cap length
  `L₀` gives `CapCutResidual … L … nsHalfD c₀ K` for all `L ≥ L₀`, with
  `K = 2π capEntryBound 1 (capCutLength L₀ r₀)`;
* **`fibreForm_uniformGap_of_ext`** and **`fibreForm_uniformGap`**: the uniform fibre gap with
  the single residual hypothesis **`BaseExteriorCoercive`** (exterior coercivity with boundary
  energy `nsHalfD`, at one cap length and one cut radius).

**The residual `BaseExteriorCoercive`.** `X°_cap(L₀, r₀)` is the compact base surface with the two
disks `|z| < r₀` of the marked charts removed (its metric outside the disks is the matched
capped metric, flat `|z|⁻²|dz|²` on `r₀ ≤ |z| ≤ ¼`), and `nsHalfD` is one half of the `∂̄`-DtN
energy of the semi-infinite NS cylinders `{|z| < r₀}` with the cylinder metric. So the statement
is the coercivity of the base with two **infinite NS ends**. Its kernel (`q° + D = 0`) consists of
holomorphic sections on the exterior whose boundary modes are all `ν > 0`, i.e. which extend
holomorphically and decaying into both NS ends: `L²` holomorphic spinors of the base with the two
NS ends, equivalently holomorphic sections of the spin bundle `𝒮` of the compact base vanishing
at the two marked points to order `ν = ½` in the NS frame `(dz)^{1/2}`, i.e. `H⁰(X, 𝒮)` for the
NS twist. Coercivity is `h⁰ = 0` of that bundle plus a compactness argument (Rellich on the
compact exterior, the trace on the cut circles, and the fact that the `D`-form controls the
negative modes).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.UniformGap ArithCoh.Jorgenson.Gluing.DirichletConcrete
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedGapChart
open ArithCoh.Jorgenson.Gluing.CappedInputs ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### Exterior coercivity and its transport -/

section Abstract

variable {V₁ V₂ B₁ B₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]

/-- **Exterior coercivity with the boundary energy `D`.** -/
def ExtCoercive (G : KerClosedForm V₁ B₁) (D : B₁ → ℝ) (c₀ : ℝ) : Prop :=
  ∀ v, c₀ * (G.m v v + ‖G.γ v‖ ^ 2) ≤ G.q v v + D (G.γ v)

/-- **Transport along a trace isometry** (any `U`; the source carries `D ∘ U`). -/
theorem ExtCoercive.of_traceIso {G : KerClosedForm V₁ B₁} {G' : KerClosedForm V₂ B₂}
    {U : B₁ ≃ₗᵢ[ℝ] B₂} (I : TraceIso G G' U) {D : B₂ → ℝ} {c₀ : ℝ}
    (h : ExtCoercive G (fun φ => D (U φ)) c₀) : ExtCoercive G' D c₀ := by
  intro v
  have e : I.L (I.L.symm v) = v := I.L.apply_symm_apply v
  have h' := h (I.L.symm v)
  have hq := I.q_L (I.L.symm v) (I.L.symm v)
  have hm := I.m_L (I.L.symm v) (I.L.symm v)
  have hγ := I.γ_L (I.L.symm v)
  rw [e] at hq hm hγ
  rw [hq, hm, hγ, LinearIsometryEquiv.norm_map]
  exact h'

/-- Transport backwards along a trace isometry. -/
theorem ExtCoercive.of_traceIso_symm {G : KerClosedForm V₁ B₁} {G' : KerClosedForm V₂ B₂}
    {U : B₁ ≃ₗᵢ[ℝ] B₂} (I : TraceIso G G' U) {D : B₂ → ℝ} {c₀ : ℝ}
    (h : ExtCoercive G' D c₀) : ExtCoercive G (fun φ => D (U φ)) c₀ := by
  refine ExtCoercive.of_traceIso I.symm fun v => ?_
  have := h v
  simpa only [LinearIsometryEquiv.apply_symm_apply] using this

end Abstract

/-! ### The reference plumbing parameter -/

/-- The reference plumbing parameter `τ = r₀²/2` for the cut radius `r₀`. -/
def refParam {r₀ : ℝ} (h0 : 0 < r₀) (h : r₀ < 1 / 4) : Parameter where
  value := ((r₀ ^ 2 / 2 : ℝ) : ℂ)
  nonzero := by
    have : (r₀ ^ 2 / 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  small := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith

theorem norm_refParam {r₀ : ℝ} (h0 : 0 < r₀) (h : r₀ < 1 / 4) :
    ‖(refParam h0 h).value‖ = r₀ ^ 2 / 2 := by
  change ‖((r₀ ^ 2 / 2 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem refParam_h₁ {r₀ : ℝ} (h0 : 0 < r₀) (h : r₀ < 1 / 4) :
    4 * ‖(refParam h0 h).value‖ < r₀ / 2 := by
  rw [norm_refParam]; nlinarith

theorem refParam_h₁₂ {r₀ : ℝ} (h0 : 0 < r₀) : r₀ / 2 < r₀ := by linarith

theorem refParam_radius {r₀ : ℝ} (h0 : 0 < r₀) (h : r₀ < 1 / 4) :
    ‖(refParam h0 h).value‖ / (r₀ / 2) = r₀ := by
  rw [norm_refParam]; field_simp

/-! ### The exterior is independent of the cap length -/

section Transport

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- The exterior coercivity does not depend on the proofs of the cut constraints, and the second
cut radius may be rewritten. -/
theorem extCoercive_congr (L : ℝ) {r₁ r₂ r₂' : ℝ} (h : r₂ = r₂')
    (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
    (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)
    (l₂ : Real.sqrt 2 * capRadius L < r₂') (l₂' : r₂' < 1 / 4) (D : TwoCircleTraceSpace → ℝ)
    (c₀ : ℝ) :
    ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc) D c₀ ↔
      ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' l₂ l₂' Pc) D c₀ := by
  subst h
  rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior input transports between cap lengths**, through the fibre exterior of one
plumbing parameter `τ` (the same unitary `extU τ` at every cap length). -/
theorem matchedCapOutside_ext_transport_aux {τ : Parameter} {ρ₁ ρ₂ : ℝ}
    (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) {L₀ L : ℝ}
    (k₁₀ : Real.sqrt 2 * capRadius L₀ < ρ₂) (k₂₀ : Real.sqrt 2 * capRadius L₀ < ‖τ.value‖ / ρ₁)
    (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁)
    {D : TwoCircleTraceSpace → ℝ} {c₀ : ℝ}
    (hext : ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L₀ k₁₀ h₂ k₂₀
      (second_radius_lt h₁ h₁₂ h₂) Pc) D c₀) :
    ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc) D c₀ := by
  have I₀ := OutsideTransfer.traceIso (exteriorSmoothTransfer B S P e₁ e₂ he₁ he₂ hcharts A
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) Pc h₁ h₁₂ h₂ L₀ k₁₀ k₂₀).toData
  have I := OutsideTransfer.traceIso (exteriorSmoothTransfer B S P e₁ e₂ he₁ he₂ hcharts A
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) Pc h₁ h₁₂ h₂ L k₁ k₂).toData
  exact ExtCoercive.of_traceIso I (ExtCoercive.of_traceIso_symm I₀ hext)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior input at one cap length gives it at every cap length** (same cut radius
`r₀` at both marked points, same `D`, same `c₀`). -/
theorem matchedCapOutside_ext_transport {r₀ L₀ L : ℝ} (hr₀ : r₀ < 1 / 4)
    (k₀ : Real.sqrt 2 * capRadius L₀ < r₀) (k : Real.sqrt 2 * capRadius L < r₀)
    {D : TwoCircleTraceSpace → ℝ} {c₀ : ℝ}
    (hext : ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L₀ k₀ hr₀ k₀ hr₀ Pc)
      D c₀) :
    ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k hr₀ k hr₀ Pc) D c₀ := by
  have h0 : 0 < r₀ := pos_of_matched L k
  have e := refParam_radius h0 hr₀
  have h₁ := refParam_h₁ h0 hr₀
  have h₁₂ := refParam_h₁₂ h0
  have k₂₀ : Real.sqrt 2 * capRadius L₀ < ‖(refParam h0 hr₀).value‖ / (r₀ / 2) := by rwa [e]
  have k₂ : Real.sqrt 2 * capRadius L < ‖(refParam h0 hr₀).value‖ / (r₀ / 2) := by rwa [e]
  have hext' := (extCoercive_congr B S hcharts A P e₁ e₂ he₁ he₂ Pc L₀ e.symm k₀ hr₀ k₀ hr₀ k₂₀
    (second_radius_lt h₁ h₁₂ hr₀) D c₀).1 hext
  have h := matchedCapOutside_ext_transport_aux B S hcharts A P e₁ e₂ he₁ he₂ Pc h₁ h₁₂ hr₀
    k₀ k₂₀ k k₂ hext'
  exact (extCoercive_congr B S hcharts A P e₁ e₂ he₁ he₂ Pc L e k hr₀ k₂
    (second_radius_lt h₁ h₁₂ hr₀) k hr₀ D c₀).1 h

/-! ### The residual inputs from the exterior coercivity at one cap length -/

/-- The flat-cylinder length of the reference cut grows with the cap length. -/
theorem refCut_length {r₀ L₀ L : ℝ} (_hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) (hL : L₀ ≤ L) :
    Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L₀) ≤
      Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L) := by
  have h := Real.log_le_log (sqrt_two_mul_capRadius_pos L)
    (mul_le_mul_of_nonneg_left (capRadius_anti hL) (Real.sqrt_nonneg 2))
  linarith

theorem refCut_length_pos {r₀ L₀ : ℝ} (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) :
    0 < Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L₀) := by
  have := log_sqrt_two_lt hL₀
  linarith

/-- The `L`-uniform extension constant at the reference cut. -/
def refExtK (L₀ r₀ : ℝ) : ℝ :=
  2 * π * capEntryBound 1 (Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L₀))

theorem refExtK_nonneg {r₀ L₀ : ℝ} (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) :
    0 ≤ refExtK L₀ r₀ := by
  have := capEntryBound_nonneg one_pos (refCut_length_pos hL₀)
  unfold refExtK
  positivity

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`CapCutResidual` for all `L ≥ L₀` from the exterior coercivity at `L₀`**, with
`D = nsHalfD` and `K = refExtK L₀ r₀`. -/
theorem capCutResidual_of_ext {r₀ L₀ : ℝ} (hr₀ : r₀ < 1 / 4)
    (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) {c₀ : ℝ}
    (hext : ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L₀ hL₀ hr₀ hL₀ hr₀ Pc)
      nsHalfD c₀) (L : ℝ) (hL : L₀ ≤ L) :
    CapCutResidual B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀ (refCut hL₀ hL) hr₀
      nsHalfD c₀ (refExtK L₀ r₀) where
  ext := matchedCapOutside_ext_transport B S hcharts A P e₁ e₂ he₁ he₂ Pc hr₀ hL₀
    (refCut hL₀ hL) hext
  capD := matchedCapPair_capD B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀
    (refCut hL₀ hL) hr₀
  extension := matchedCapPair_extension B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀
    (refCut hL₀ hL) hr₀ (refCut_length_pos hL₀) (refCut_length hL₀ hL) (refCut_length hL₀ hL)

/-! ### The uniform fibre gap -/

/-- **The residual geometric input**: the exterior of the matched capped base at **one** cap
length `L₀` and **one** cut radius `r₀` is coercive with the boundary energy `nsHalfD` (one half
of the `∂̄`-DtN energy of the semi-infinite NS cylinders), i.e. the base with two infinite NS ends
carries no `L²` holomorphic spinor (`h⁰ = 0`), quantitatively. -/
def BaseExteriorCoercive : Prop :=
  ∃ (r₀ L₀ : ℝ) (hr₀ : r₀ < 1 / 4) (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) (c₀ : ℝ), 0 < c₀ ∧
    ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L₀ hL₀ hr₀ hL₀ hr₀ Pc) nsHalfD c₀

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The uniform fibre gap from the exterior coercivity at one cap length**, explicit constants. -/
theorem fibreForm_uniformGap_of_ext {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) {r₀ L₀ : ℝ} (hr₀ : r₀ < 1 / 4)
    (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hext : ExtCoercive (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L₀ hL₀ hr₀ hL₀ hr₀ Pc)
      nsHalfD c₀) :
    ∃ Γ ρ : ℝ, 0 < ρ ∧ ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ‖τ.value‖ < ρ →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
        (min (1 / 16) (KerClosedSplitting.cutGap c₀ (258 * (1 + refExtK L₀ r₀))) / 2) 1 Γ :=
  fibreForm_uniformGap_of_residual B S hcharts A P e₁ e₂ he₁ he₂ Pc hρ₁ h₁₂ h₂ hr₀ hL₀ hc₀
    (refExtK_nonneg hL₀)
    (capCutResidual_of_ext B S hcharts A P e₁ e₂ he₁ he₂ Pc hr₀ hL₀ hext)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The uniform fibre gap** with the single residual `BaseExteriorCoercive`. -/
theorem fibreForm_uniformGap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (hX : BaseExteriorCoercive B S hcharts A P e₁ e₂ he₁ he₂ Pc) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Γ ρ : ℝ, 0 < ρ ∧ ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁),
      8 * ‖τ.value‖ ≤ ρ₁ → ‖τ.value‖ < ρ →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂) δ 1 Γ := by
  obtain ⟨r₀, L₀, hr₀, hL₀, c₀, hc₀, hext⟩ := hX
  refine ⟨min (1 / 16) (KerClosedSplitting.cutGap c₀ (258 * (1 + refExtK L₀ r₀))) / 2,
    half_pos (lt_min (by norm_num) (KerClosedSplitting.cutGap_pos hc₀ ?_)), ?_⟩
  · have := refExtK_nonneg hL₀
    positivity
  exact fibreForm_uniformGap_of_ext B S hcharts A P e₁ e₂ he₁ he₂ Pc hρ₁ h₁₂ h₂ hr₀ hL₀ hc₀ hext

end Transport

/-! ### The capped gap of the gate assembly -/

section Gate

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The capped residual of the gate assembly** (`GluingAssembly.CappedUniformGap`, any cut
radius `r₀`) from the single residual `BaseExteriorCoercive` (analytic partition). -/
theorem gluingAssembly_cappedUniformGap
    (hX : BaseExteriorCoercive B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P))
    (r₀ : ℝ) : GluingAssembly.CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀ := by
  obtain ⟨r, L₀, hr, hL₀, c₀, hc₀, hext⟩ := hX
  have hK := refExtK_nonneg hL₀
  refine ⟨KerClosedSplitting.cutGap c₀ (258 * (1 + refExtK L₀ r)),
    KerClosedSplitting.cutGap_pos hc₀ (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL h₁ h₂ u
  exact cappedUniformGap_of_residual B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P) hr
    hL₀ hc₀ hK (capCutResidual_of_ext B S hcharts A P e₁ e₂ he₁ he₂ (spinAnalyticPartition P) hr
      hL₀ hext) L hL r₀ r₀ h₁ h₂ h₁ h₂ u

end Gate

end ArithCoh.Jorgenson.Gluing.ExteriorGap
