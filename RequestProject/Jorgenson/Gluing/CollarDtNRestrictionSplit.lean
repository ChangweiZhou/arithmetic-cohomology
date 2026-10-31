module

public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionMap
public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionOutside
public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpaceModel

/-!
# The two-circle splitting of the flat-neck NS form (gluing route, B4b/B6)

Discharges the hypotheses of `twoCircle_R_eq_add_annulus` for the flat-fibre NS two-circle cut
`plumbingSpinTwoCircleCut` (`4|τ| < ρ₁ < ρ₂ < ¼`, `L = log (ρ₂/ρ₁) > 0`), **up to the two
`H¹₀`-density statements** `hDa`, `hDo`.

* `ρa = annRestr` (`CollarDtNRestrictionMap`), `γa = annRestr_γ`;
* the outside piece `nsOutside = outsideKerClosedForm (nsForm) (annulus piece) ρa …`
  (`CollarDtNRestrictionOutside`), `ρo = nsOutRestr = outRestr …`, with `γo`, `q_split`,
  `ι_split` exact (`outRestr_γ`, `outRestr_q_split`, `outRestr_ι_split`);
* `nsOutRestr_eq_zero_of_supp`: a smooth section whose coefficients vanish off the **open**
  annulus `ρ₁ < |z| < ρ₂` of the neck chart (in every chart) has `ρo = 0` — its outside energy
  vanishes by the *equality* case of the localized identity, its traces by vanishing on the circles;
* `annRestr_eq_zero_of_vanish`: a smooth section whose neck-chart coefficient and ∂̄-coefficient
  vanish on the **closed** annulus has `ρa = 0`;
* `glue_ann`, `glue_out` follow (`glue_ann_of_dense`, `glue_out_of_dense`: `ρa` on `ker ρo` and `ρo`
  on `ker ρa` have closed range) from:
  - `hDa`: every zero-trace `w ∈ Va ½ L` is a limit of `ΦVa (annSmooth f)` with `f` supported in
    the open annulus;
  - `hDo`: every zero-trace `w` of the outside space is a limit of `ρo f` with `f` vanishing on
    the closed annulus.

**Main result** `nsTwoCircle_R_eq_add_annulus`:
`(plumbingSpinTwoCircleClosedForm …).R μ = (nsOutside …).R μ + (2π) • annulusDtNOp ½ μ L`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section Split

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- The annulus piece `annulusKerClosedForm ½ (L > 0)`. -/
abbrev nsAnn := annulusKerClosedForm (1 / 2) (annLength_pos τ h₁ h₁₂ h₂)

/-- **The outside piece** of the NS two-circle cut: the form closure of the outside energy
(`outsideKerClosedForm`). -/
abbrev nsOutside :=
  outsideKerClosedForm (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)

/-- **The outside restriction `ρo`** (`outRestr`); `γo`, `q_split`, `ι_split` are
`outRestr_γ`, `outRestr_q_split`, `outRestr_ι_split`. -/
abbrev nsOutRestr :=
  outRestr (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)

/-! ### Sections supported in, or vanishing on, the annulus -/

/-- The two-circle trace vanishes if the neck-chart coefficient vanishes on both circles. -/
theorem nsTrace_eq_zero (f : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hc : ∀ z : ℂ, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        (Sum.inr ()) z = 0) :
    (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = 0 := by
  have hρ₁ := ρ₁_pos τ h₁.le
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hz : ∀ (c : NeckCircle (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)),
      c.j = Sum.inr () → (c.r₀ = ρ₁ ∨ c.r₀ = ρ₂) →
      traceSmooth c Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f = 0 := by
    intro c hj hr
    ext n
    rw [traceSmooth_apply]
    refine traceCoord_eq_zero_of c f (fun θ => ?_) n
    rw [hj]
    refine hc _ ?_
    rw [norm_cyl, Real.exp_log c.r₀_pos]
    exact hr
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (twoTrace Pt _ _ _ _).fst = 0
    rw [twoTrace_fst, graphReal_apply, neckTraceReal_ofSmooth, hz _ rfl (Or.inl rfl)]
    rfl
  · change (twoTrace Pt _ _ _ _).snd = 0
    rw [twoTrace_snd, graphReal_apply, neckTraceReal_ofSmooth, hz _ rfl (Or.inr rfl)]
    rfl

/-- The annulus ∂̄-energy of `ρa (graph f)` is the neck-chart ∂̄-density over the annulus. -/
theorem annRestr_graph_q_eq (f) :
    qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [annRestr_graph, qVa_ΦVa]
  change 1 / 4 * rectPair _ (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f))
    (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f)) = _
  exact annTriple_dbar_eq B τ S P e₁ e₂ he₁ he₂ hcharts A h₁.le h₁₂ h₂.le _

/-- The annulus `L²` mass of `ρa (graph f)` is the neck-chart `L²` density over the annulus. -/
theorem annRestr_graph_m_eq (f) :
    mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [annRestr_graph, mVa_ΦVa]
  change 1 * rectPair _ (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f).1
    (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f).1 = _
  exact annTriple_mass_eq B τ S P e₁ e₂ he₁ he₂ hcharts A h₁.le h₁₂ h₂.le _

set_option maxHeartbeats 2000000 in
/-- **Sections supported in the open annulus have zero outside restriction.** -/
theorem nsOutRestr_eq_zero_of_supp (f : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion ρ₁ ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) :
    nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = 0 := by
  have hsub := annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le h₁₂ h₂.le
  have hsupp' : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ()) (annRegion ρ₁ ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono (openAnnRegion_subset ρ₁ ρ₂) i h)
  have hq : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) =
      qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) := by
    rw [annRestr_graph_q_eq, integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
      hsub (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f
  have hm : ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ ^ 2 =
      mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) := by
    rw [annRestr_graph_m_eq, integral_region_scalarDensity_eq Pt _ _ _ _
      (measurableSet_annRegion ρ₁ ρ₂) hsub (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f
  have hγ := nsTrace_eq_zero B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f (fun z hz => by
    refine (hsupp _ z fun h => ?_).1
    rw [regionPull_self ((openAnnRegion_subset ρ₁ ρ₂).trans hsub)] at h
    have k1 : ρ₁ < ‖z‖ := h.1
    have k2 : ‖z‖ < ρ₂ := h.2
    rcases hz with hz | hz
    · rw [hz] at k1; exact lt_irrefl _ k1
    · rw [hz] at k2; exact lt_irrefl _ k2)
  exact outRestr_eq_zero_of _ _ _ _ _ hq hm hγ

set_option maxHeartbeats 2000000 in
/-- **Sections vanishing on the closed annulus have zero annulus restriction.** -/
theorem annRestr_eq_zero_of_vanish (f : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hvan : ∀ z ∈ closedAnnRegion ρ₁ ρ₂,
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        (Sum.inr ()) z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        (Sum.inr ()) z = 0) :
    annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = 0 := by
  have hq : qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) = 0 := by
    rw [annRestr_graph_q_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ annRegion ρ₁ ρ₂
    · rw [indicator_of_mem hz, complexFibreLineDbarEnergyDensity,
        (hvan z (annRegion_subset_closed ρ₁ ρ₂ hz)).2]
      simp
    · rw [indicator_of_notMem hz]; rfl
  have hm : mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) = 0 := by
    rw [annRestr_graph_m_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ annRegion ρ₁ ρ₂
    · rw [indicator_of_mem hz, complexFibreLineScalarEnergyDensity,
        (hvan z (annRegion_subset_closed ρ₁ ρ₂ hz)).1]
      simp
    · rw [indicator_of_notMem hz]; rfl
  have hγ := nsTrace_eq_zero B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f (fun z hz => by
    refine (hvan z ?_).1
    rcases hz with hz | hz
    · exact ⟨show ρ₁ ≤ ‖z‖ by rw [hz], show ‖z‖ ≤ ρ₂ by rw [hz]; exact h₁₂.le⟩
    · exact ⟨show ρ₁ ≤ ‖z‖ by rw [hz]; exact h₁₂.le, show ‖z‖ ≤ ρ₂ by rw [hz]⟩)
  have h1 := norm_sq_Va (1 / 2) (Real.log (ρ₂ / ρ₁))
    (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
  rw [hq, hm, annRestr_γ, hγ, norm_zero] at h1
  have h2 : ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ ^ 2 = 0 := by
    rw [h1]; ring
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)

/-! ### The splitting and `R = Fo.R + 2π • annulusDtNOp` -/

/-- **`R = N_out + 2π • annulusDtNOp` for the flat-neck NS two-circle form**, all hypotheses of
`twoCircle_R_eq_add_annulus` discharged except the two `H¹₀`-density statements:

* `hDa`: every zero-trace annulus element is a limit of annulus sections of smooth sections
  supported (in every chart) in the open annulus `ρ₁ < |z| < ρ₂` of the neck chart;
* `hDo`: every zero-trace element of the outside space is a limit of outside restrictions of
  smooth sections whose neck coefficient and ∂̄-coefficient vanish on `ρ₁ ≤ |z| ≤ ρ₂`. -/
theorem nsTwoCircle_R_eq_add_annulus
    (hDa : ∀ w : Va (1 / 2) (Real.log (ρ₂ / ρ₁)), γVa _ _ w = 0 →
      w ∈ closure {x | ∃ f : ComplexFibreLineEnergySection
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
        (∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
            (Sum.inr ()) (openAnnRegion ρ₁ ρ₂) i →
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _
            (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) ∧
        ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f) = x})
    (hDo : ∀ w, (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ w = 0 →
      w ∈ closure {x | ∃ f : ComplexFibreLineEnergySection
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
        (∀ z ∈ closedAnnRegion ρ₁ ρ₂,
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
            (Sum.inr ()) z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
            (Sum.inr ()) z = 0) ∧
        nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = x})
    {μ : ℝ} (hμ : 0 < μ) :
    (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) := by
  refine R_eq_outside_add_two_pi_annulusDtNOp (annLength_pos τ h₁ h₁₂ h₂)
    (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_γ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) _ _ (fun w hw => ?_) (fun w hw => ?_) hμ
  · refine closure_mono ?_ (hDa w hw)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f,
      nsOutRestr_eq_zero_of_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f hf,
      annRestr_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f⟩
  · refine closure_mono ?_ (hDo w hw)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f,
      annRestr_eq_zero_of_vanish B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f hf, rfl⟩

end Split

end ArithCoh.Jorgenson.Gluing.CollarDtN
