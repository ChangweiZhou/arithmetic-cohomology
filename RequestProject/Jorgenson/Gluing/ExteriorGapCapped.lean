module

public import RequestProject.Jorgenson.Gluing.ExteriorGapFibre
public import RequestProject.Jorgenson.Gluing.CappedGapChartClosure

/-!
# The `L`-uniform gap of the matched capped base through the cut (T6, (i), R2)

The matched capped base at cap length `L`, cut at `|z| = r₁, r₂`, splits (`matchedCapSplitting'`)
into the exterior `X°_cap = matchedCapOutside` and the cap pair `matchedCapPair`. The gap through
the cut (`ExteriorGap.KerClosedSplitting.gap_of_cut_ext`) needs, besides what is committed
(`q ≥ 0` on both pieces, here `matchedCapOutside_q_nonneg`, `matchedCapPair_q_nonneg`; the cap
Poincaré inequality `matchedCap_poincare`, gap `1/64` on zero trace, uniform in `L`), exactly the
three inputs of **`CapCutResidual L … D c₀ K`**, for a function `D` on the trace space:

* `ext`: `c₀ (m°(v) + ‖γ v‖²) ≤ q°(v) + D(γ v)` on `X°_cap` — coercivity of the exterior with the
  boundary energy `D` attached at the cut circles. With `D` the `∂̄`-DtN energy of two
  **semi-infinite** NS cylinders (mode-wise `¼(κ_ν − ν) = ¼(|ν| − ν)`, zero on the modes that
  extend holomorphically into the cylinder) this is a statement about the **fixed** exterior with
  infinite NS ends: by compactness it is equivalent to the absence of `L²` holomorphic sections
  there, i.e. **`h⁰ = 0` for the spin line bundle of the base** (no harmonic spinors);
  for fixed cut radii the exterior is geometrically independent of `L` (`capProfile'` is the flat
  cylinder for `|z|² ≥ 2 capRadius(L)²`), so `ext` at one `L` gives it for all `L` once the
  exteriors are identified (`ext_of_traceIso`);
* `capD`: `D(γ w) ≤ qᵃ(w)` — the cap DtN dominates `D`; mode-wise `¼(cutDtN_L − ν) ≥ ½ · ¼(κ_ν − ν)`
  for `L` large, by `nsCap_sum_le` / `capDiskOp_eq_capInnerDtN` (with `D` taken as one half of the
  semi-infinite DtN energy);
* `extension`: a right inverse `S` of the cap trace with `qᵃ(Sφ) + mᵃ(Sφ) ≤ K ‖φ‖²` (a fixed
  extension into the flat collar next to the cut circle, where all caps agree).

Results:

* **`matchedCapForm_gap_of_residual`**: `CapCutResidual … D c₀ K` gives
  `cutGap c₀ (258 (1 + K)) ‖ι u‖² ≤ q(u)` for the matched capped form at that `L`;
* **`cappedUniformGap_of_residual`**: residuals at one reference radius `r₀` for all `L ≥ L₀` with
  **one** `D, c₀, K` give `CappedUniformGap … (cutGap c₀ (258 (1 + K))) L₀` (every admissible cut);
* **`fibreForm_uniformGap_of_residual`**: hence the uniform fibre bounds
  `UniformFormBounds … (min (1/16) δ / 2) 1 Γ`, `δ = cutGap c₀ (258 (1 + K)) > 0`, for all small `τ`
  (through `fibreForm_uniformGap_of_cappedGap`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.UniformGap ArithCoh.Jorgenson.Gluing.DirichletConcrete
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedGapChart
open ArithCoh.Jorgenson.Gluing.ExteriorIso
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### Transport of the exterior input along a trace isometry -/

section Transport

variable {V₁ V₂ B : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- **The exterior input transports along a `TraceIso` with `U = id`.** -/
theorem ext_of_traceIso {G : KerClosedForm V₁ B} {G' : KerClosedForm V₂ B}
    (I : TraceIso G G' (LinearIsometryEquiv.refl ℝ B)) (D : B → ℝ) {c₀ : ℝ}
    (hext : ∀ v, c₀ * (G.m v v + ‖G.γ v‖ ^ 2) ≤ G.q v v + D (G.γ v)) (v : V₂) :
    c₀ * (G'.m v v + ‖G'.γ v‖ ^ 2) ≤ G'.q v v + D (G'.γ v) := by
  have e : I.L (I.L.symm v) = v := I.L.apply_symm_apply v
  have h := hext (I.L.symm v)
  have hq := I.q_L (I.L.symm v) (I.L.symm v)
  have hm := I.m_L (I.L.symm v) (I.L.symm v)
  have hγ := I.γ_L (I.L.symm v)
  rw [e] at hq hm hγ
  rw [hq, hm, hγ]
  exact h

end Transport

/-! ### The capped pieces -/

/-- The outside piece of any splitting datum has `q ≥ 0`. -/
theorem outside_q_nonneg {V B H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Va : Type*} [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
    (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2) (v) :
    0 ≤ (outsideKerClosedForm F Fa ρa hq hm).q v v := by
  rw [outsideKerClosedForm_q, outQV_apply]; exact real_inner_self_nonneg

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
theorem matchedCapOutside_q_nonneg (v) :
    0 ≤ (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q v v :=
  outside_q_nonneg _ _ _ _ _ v

theorem matchedCapPair_q_nonneg (w) :
    0 ≤ (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q w w := by
  show 0 ≤ gQ _ _ _ w w
  rw [gQ_apply]; exact real_inner_self_nonneg

/-- **The committed cap Poincaré inequality on the cap pair** (gap `1/64` on zero trace). -/
theorem matchedCapPair_gap (w)
    (hw : (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ w = 0) :
    1 / 64 * (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).m w w ≤
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q w w :=
  matchedCap_poincare L (pos_of_matched L k₁) (pos_of_matched L k₂) (by linarith) (by linarith)
    w hw

/-- **The residual inputs of the gap through the cut at cap length `L`.** -/
structure CapCutResidual (D : TwoCircleTraceSpace → ℝ) (c₀ K : ℝ) : Prop where
  /-- Exterior coercivity with the boundary energy `D` (`h⁰ = 0` of the base). -/
  ext : ∀ v, c₀ * ((matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).m v v +
      ‖(matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ v‖ ^ 2) ≤
    (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q v v +
      D ((matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ v)
  /-- The cap DtN dominates `D`. -/
  capD : ∀ w, D ((matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ w) ≤
    (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q w w
  /-- A bounded extension of traces into the cap pair. -/
  extension : ∃ Sx : TwoCircleTraceSpace → matchedCapV L (pos_of_matched L k₁) (pos_of_matched L k₂),
    (∀ φ, (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ (Sx φ) = φ) ∧
    ∀ φ, (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q (Sx φ) (Sx φ) +
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).m (Sx φ) (Sx φ) ≤
        K * ‖φ‖ ^ 2

set_option maxHeartbeats 1000000 in
/-- **The gap of the matched capped base from the residual inputs**, with the explicit constant
`cutGap c₀ (258 (1 + K))`. -/
theorem matchedCapForm_gap_of_residual {D : TwoCircleTraceSpace → ℝ} {c₀ K : ℝ} (hc₀ : 0 < c₀)
    (hK : 0 ≤ K) (R : CapCutResidual B S hcharts A P e₁ e₂ he₁ he₂ Pc L k₁ k₁' k₂ k₂' D c₀ K) (u) :
    KerClosedSplitting.cutGap c₀ (258 * (1 + K)) *
        ‖(matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).ι u‖ ^ 2 ≤
      (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q u u := by
  obtain ⟨Sx, hSγ, hSK⟩ := R.extension
  have h := KerClosedSplitting.gap_of_cut_ext
    (matchedCapSplitting' B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc) D hc₀
    (by norm_num : (0 : ℝ) < 1 / 64) hK
    (matchedCapOutside_q_nonneg B S hcharts A P e₁ e₂ he₁ he₂ Pc L k₁ k₁' k₂ k₂')
    (matchedCapPair_q_nonneg B S hcharts A P e₁ e₂ he₁ he₂ Pc L k₁ k₁' k₂ k₂')
    R.ext R.capD (matchedCapPair_gap B S hcharts A P e₁ e₂ he₁ he₂ Pc L k₁ k₁' k₂ k₂')
    Sx hSγ hSK u
  rw [KerClosedForm.ofClosedForm_m_apply, real_inner_self_eq_norm_sq] at h
  have e : (4 / (1 / 64 : ℝ) + 2) * (1 + K) = 258 * (1 + K) := by norm_num
  rw [e] at h
  exact h

end Capped

/-! ### Uniformity in the cap length -/

theorem capRadius_anti {L₀ L : ℝ} (h : L₀ ≤ L) : capRadius L ≤ capRadius L₀ := by
  unfold capRadius
  gcongr

section Uniform

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- The reference cut at radius `r₀` is admissible for every `L ≥ L₀`. -/
theorem refCut {r₀ L₀ L : ℝ} (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) (hL : L₀ ≤ L) :
    Real.sqrt 2 * capRadius L < r₀ :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (capRadius_anti hL) (Real.sqrt_nonneg 2)) hL₀

set_option maxHeartbeats 1000000 in
/-- **The `L`-uniform capped gap from the residual inputs** at one reference radius `r₀`, for all
`L ≥ L₀`, with one `D`, `c₀`, `K`. -/
theorem cappedUniformGap_of_residual {r₀ L₀ : ℝ} (hr₀ : r₀ < 1 / 4)
    (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) {D : TwoCircleTraceSpace → ℝ} {c₀ K : ℝ}
    (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (R : ∀ L (hL : L₀ ≤ L), CapCutResidual B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀
      (refCut hL₀ hL) hr₀ D c₀ K) :
    CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ Pc
      (KerClosedSplitting.cutGap c₀ (258 * (1 + K))) L₀ := by
  intro L hL r₁ r₂ k₁ k₁' k₂ k₂' v
  exact atlasClosedForm_gap_indep Pc _ _ _ _ _ _
    (matchedCapForm_gap_of_residual B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀
      (refCut hL₀ hL) hr₀ hc₀ hK (R L hL)) v

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The uniform fibre gap from the residual inputs of the capped cut.** -/
theorem fibreForm_uniformGap_of_residual {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) {r₀ L₀ : ℝ} (hr₀ : r₀ < 1 / 4)
    (hL₀ : Real.sqrt 2 * capRadius L₀ < r₀) {D : TwoCircleTraceSpace → ℝ} {c₀ K : ℝ}
    (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (R : ∀ L (hL : L₀ ≤ L), CapCutResidual B S hcharts A P e₁ e₂ he₁ he₂ Pc L (refCut hL₀ hL) hr₀
      (refCut hL₀ hL) hr₀ D c₀ K) :
    ∃ Γ ρ : ℝ, 0 < ρ ∧ ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ‖τ.value‖ < ρ →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
        (min (1 / 16) (KerClosedSplitting.cutGap c₀ (258 * (1 + K))) / 2) 1 Γ :=
  fibreForm_uniformGap_of_cappedGap B S hcharts A P e₁ e₂ he₁ he₂ Pc hρ₁ h₁₂ h₂
    (KerClosedSplitting.cutGap_pos hc₀ (by positivity))
    (cappedUniformGap_of_residual B S hcharts A P e₁ e₂ he₁ he₂ Pc hr₀ hL₀ hc₀ hK R)

end Uniform

end ArithCoh.Jorgenson.Gluing.ExteriorGap
