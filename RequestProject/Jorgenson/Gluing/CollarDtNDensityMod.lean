module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityModCut

/-!
# The trace-small modification `hMod` and `R = R_out + 2π • annulusDtNOp` (gluing route, B6)

Proof of the hypothesis `hMod` of `nsTwoCircle_R_eq_add_annulus_of_mod`, hence the NS two-circle
splitting with **no density hypotheses** (`nsTwoCircle_R_eq_add_annulus''`).

Route (no cylinder estimates by hand). Enlarge the annulus `[ρ₁, ρ₂]` to `[r₁, r₂]`
(`4|τ| < r₁ < ρ₁`, `ρ₂ < r₂ < ¼`); the two collars `C₁ = [r₁, ρ₁]`, `C₂ = [ρ₂, r₂]` are annuli of
the same kind, with their own `Va` spaces and restrictions `annRestr`. For a smooth `f`:

* `χf = cutSec (ζ F_f)` with a radial cutoff `ζ = 1` near `[ρ₁, ρ₂]`, supported in `(r₁, r₂)`;
* on each collar, the open mapping theorem gives `ℓᵢ ∈ Va(Cᵢ)` with the trace of `χf` and
  `‖ℓᵢ‖ ≤ Kᵢ ‖γ_{Cᵢ}(χf)‖ ≤ Kᵢ ‖γ f‖`; the zero-trace element `ρ_{Cᵢ}(χf) − ℓᵢ` is approximated
  (`nsAnn_hDa` on the collar) by `ρ_{Cᵢ}(fᵢ)`, `fᵢ` supported in the open collar;
* `h = χf − f₁ − f₂` equals `f` on the closed annulus, is supported in `(r₁, r₂)`, and its
  outside energy is the sum of the two collar energies (`norm_sq_nsOutRestr_collars`), each
  `≤ (Kᵢ ‖γ f‖ + ε/2)²`; `g = f − h`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Splitting an annulus integral into three -/

theorem isCompact_closedAnnRegion (r₁ r₂ : ℝ) : IsCompact (closedAnnRegion r₁ r₂) := by
  refine (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2

theorem annRegion_eq_union3 {r₁ a b r₂ : ℝ} (h1 : r₁ ≤ a) (h2 : a ≤ b) (h3 : b ≤ r₂) :
    annRegion r₁ r₂ = (annRegion r₁ a ∪ annRegion a b) ∪ annRegion b r₂ := by
  ext z
  simp only [annRegion, mem_union, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨k1, k2⟩
    rcases le_or_gt ‖z‖ a with k | k
    · exact Or.inl (Or.inl ⟨k1, k⟩)
    rcases le_or_gt ‖z‖ b with k' | k'
    · exact Or.inl (Or.inr ⟨k, k'⟩)
    · exact Or.inr ⟨k', k2⟩
  · rintro ((⟨k1, k2⟩ | ⟨k1, k2⟩) | ⟨k1, k2⟩) <;> constructor <;> linarith

theorem integral_annRegion_split {r₁ a b r₂ : ℝ} (h1 : r₁ ≤ a) (h2 : a ≤ b) (h3 : b ≤ r₂)
    {Ψ : ℂ → ℝ} (hc : ContinuousOn Ψ (closedAnnRegion r₁ r₂)) :
    ∫ z, (annRegion r₁ r₂).indicator Ψ z =
      (∫ z, (annRegion r₁ a).indicator Ψ z) + (∫ z, (annRegion a b).indicator Ψ z) +
        ∫ z, (annRegion b r₂).indicator Ψ z := by
  have hI : IntegrableOn Ψ (closedAnnRegion r₁ r₂) :=
    hc.integrableOn_compact (isCompact_closedAnnRegion r₁ r₂)
  have hint : ∀ {c d : ℝ}, r₁ ≤ c → d ≤ r₂ → Integrable ((annRegion c d).indicator Ψ) :=
    fun hc hd => (hI.mono_set fun z hz => ⟨hc.trans (le_of_lt hz.1), le_trans hz.2 hd⟩
      ).integrable_indicator (measurableSet_annRegion _ _)
  have d1 : Disjoint (annRegion r₁ a) (annRegion a b) :=
    Set.disjoint_left.mpr fun z hz hz' => by
      have := hz.2; have := hz'.1; simp only [mem_setOf_eq] at *; linarith
  have d2 : Disjoint (annRegion r₁ a ∪ annRegion a b) (annRegion b r₂) :=
    Set.disjoint_left.mpr fun z hz hz' => by
      have := hz'.1
      rcases hz with hz | hz <;> (have := hz.2; simp only [mem_setOf_eq] at *; linarith)
  rw [annRegion_eq_union3 h1 h2 h3, indicator_union_of_disjoint d2,
    integral_add ((hint le_rfl (by linarith)).add (hint (by linarith) (by linarith)) |>.congr
      (Eventually.of_forall fun z => (congrFun (indicator_union_of_disjoint d1 Ψ) z).symm))
      (hint (by linarith) le_rfl),
    indicator_union_of_disjoint d1,
    integral_add (hint le_rfl (by linarith)) (hint (by linarith) (by linarith))]

section GenericCut

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- A real cutoff supported in a chart target, as a chart test function. -/
def chartCutoff (j : 𝔛.ι) (ζ : ℂ → ℝ) (hs : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (ht : tsupport ζ ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ) :=
  ⟨ζ, hs, hc, ht⟩

theorem coe_chartCutoff (j : 𝔛.ι) (ζ : ℂ → ℝ) (hs : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (ht : tsupport ζ ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ⇑(chartCutoff 𝔛 j ζ hs hc ht) = ζ := rfl

end GenericCut

/-- Elementary arithmetic for the final estimate. -/
theorem real_bound_of_split {N q₁ m₁ q₂ m₂ T y₁ y₂ g₁ g₂ c₁ c₂ : ℝ}
    (hen : N ^ 2 = (q₁ + m₁) + (q₂ + m₂) + T ^ 2) (v₁ : y₁ ^ 2 = q₁ + m₁ + g₁ ^ 2)
    (v₂ : y₂ ^ 2 = q₂ + m₂ + g₂ ^ 2) (hy₁ : 0 ≤ y₁) (hn₁ : y₁ ≤ c₁) (hy₂ : 0 ≤ y₂)
    (hn₂ : y₂ ≤ c₂) (hT : 0 ≤ T) (hN : 0 ≤ N) : N ≤ c₁ + c₂ + T := by
  have hc₁ : 0 ≤ c₁ := hy₁.trans hn₁
  have hc₂ : 0 ≤ c₂ := hy₂.trans hn₂
  have hb₁ := pow_le_pow_left₀ hy₁ hn₁ 2
  have hb₂ := pow_le_pow_left₀ hy₂ hn₂ 2
  have key : N ^ 2 ≤ (c₁ + c₂ + T) ^ 2 := by
    nlinarith [sq_nonneg g₁, sq_nonneg g₂, mul_nonneg hc₁ hc₂, mul_nonneg hc₁ hT,
      mul_nonneg hc₂ hT]
  exact (pow_le_pow_iff_left₀ hN (by positivity) two_ne_zero).1 key

/-- **Bounded lift of the annulus trace** (open mapping). -/
theorem exists_γVa_lift (τ : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ, ∃ ℓ : Va τ L, γVa τ L ℓ = φ ∧ ‖ℓ‖ ≤ K * ‖φ‖ :=
  (γVa τ L).exists_preimage_norm_le (γVa_surjective τ hL)

/-! ### The NS neck -/

section NS

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- **Vanishing of a collar restriction**: if the neck coefficient vanishes for
`a' < |z| < b'`, `[a, b] ⊆ (a', b')`, then the restriction to the annulus `[a, b]` is zero. -/
theorem annRestr_graph_eq_zero_of {a b a' b' : ℝ} (ka : 4 * ‖τ.value‖ < a) (kab : a < b)
    (kb : b < 1 / 4) (ha' : a' < a) (hb' : b < b')
    (u : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hvan : ∀ z : ℂ, a' < ‖z‖ → ‖z‖ < b' →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u)
        (Sum.inr ()) z = 0) :
    annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) = 0 := by
  have hτ0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [annRestr_graph, ← map_zero (ΦVa (1 / 2) (Real.log (b / a)))]
  refine ΦVa_eq_of_eqOn (annLength_nonneg τ ka.le kab) _ 0 fun t ht θ => ?_
  have hLa := annLength_add τ ka.le kab
  have hs1 : Real.log a ≤ t + Real.log a := by linarith [ht.1]
  have hs2 : t + Real.log a ≤ Real.log b := by linarith [ht.2]
  have hs : t + Real.log a ∈ neckStrip τ :=
    ⟨lt_of_lt_of_le (Real.log_lt_log hτ0 (by linarith)) hs1,
      lt_of_le_of_lt hs2 (Real.log_neg hb0 (by linarith))⟩
  set F := chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ()) with hF
  have hmem := cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts hs θ
  have e1 : a ≤ ‖cyl (t + Real.log a) θ‖ := by
    rw [norm_cyl, ← Real.exp_log ha0]; exact Real.exp_le_exp.mpr (by rw [Real.log_exp]; exact hs1)
  have e2 : ‖cyl (t + Real.log a) θ‖ ≤ b := by
    rw [norm_cyl, ← Real.exp_log hb0]; exact Real.exp_le_exp.mpr hs2
  have hU : IsOpen ({z : ℂ | a' < ‖z‖} ∩ {z | ‖z‖ < b'} ∩
      (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ())).target) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter (complexFibreLineFrameChart _ _).open_target
  have hev : F =ᶠ[𝓝 (cyl (t + Real.log a) θ)] fun _ => 0 := by
    filter_upwards [hU.mem_nhds ⟨⟨show a' < _ by linarith, show _ < b' by linarith⟩, hmem⟩]
      with z hz
    rw [hF, chartRep_eq_coeff _ _ hz.2]
    exact hvan z hz.1.1 hz.1.2
  have h0 : F (cyl (t + Real.log a) θ) = 0 := hev.eq_of_nhds
  have hd : fderiv ℝ F (cyl (t + Real.log a) θ) = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  refine ⟨?_, ?_, ?_⟩
  · change annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log a)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ hs, cylFrame, ← hF, h0, mul_zero]
  · change annGs B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log a)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [annGs_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ hs, cylFrameS, cylFrame, ← hF, h0, hd]
    simp
  · change annGθ B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log a)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) t θ = 0
    rw [annGθ_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ hs, cylFrameθ, cylFrame, ← hF, h0, hd]
    simp

theorem nsForm_γ_graph_fst (u : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) :
    ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).fst =
      Realify.up (traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u) := by
  change (twoTrace Pt _ _ (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).fst = _
  rw [twoTrace_fst, graphReal_apply, neckTraceReal_ofSmooth]

theorem nsForm_γ_graph_snd (u : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) :
    ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).snd =
      Realify.up (traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u) := by
  change (twoTrace Pt _ _ (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).snd = _
  rw [twoTrace_snd, graphReal_apply, neckTraceReal_ofSmooth]

/-- The norm of the two-circle trace is the sum of the two circle traces. -/
theorem norm_sq_nsForm_γ_graph (u : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) :
    ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      ‖traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u‖ ^ 2 +
        ‖traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, nsForm_γ_graph_fst, nsForm_γ_graph_snd]
  rfl

/-- The two-circle trace is determined by the two circle traces. -/
theorem nsForm_γ_graph_eq_of (u v : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (e1 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u =
      traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) v)
    (e2 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u =
      traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) v) :
    (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt v) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).fst =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt v)).fst
    rw [nsForm_γ_graph_fst, nsForm_γ_graph_fst, e1]
  · change ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)).snd =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt v)).snd
    rw [nsForm_γ_graph_snd, nsForm_γ_graph_snd, e2]

set_option maxHeartbeats 2000000 in
/-- **The outside energy of a section supported in `(r₁, r₂)` is the energy of the two collars**
`[r₁, ρ₁]`, `[ρ₂, r₂]` plus the squared trace. -/
theorem norm_sq_nsOutRestr_collars {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁)
    (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4)
    (u : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0) :
    ‖nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      (qVa (1 / 2) (Real.log (ρ₁ / r₁))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
        mVa (1 / 2) (Real.log (ρ₁ / r₁))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))) +
      (qVa (1 / 2) (Real.log (r₂ / ρ₂))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
        mVa (1 / 2) (Real.log (r₂ / ρ₂))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))) +
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 := by
  have hr12 : r₁ < r₂ := k₁₁.trans (h₁₂.trans k₂₂)
  have hsub := annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le hr12 k₂.le
  have hcsub := closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le hr12 k₂.le
  have hsupp' : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ()) (annRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono (openAnnRegion_subset r₁ r₂) i h)
  have hq : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) =
      ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion r₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u
  have hm : ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_scalarDensity_eq Pt _ _ _ _ (measurableSet_annRegion r₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u
  have sq := integral_annRegion_split k₁₁.le h₁₂.le k₂₂.le
    ((complexFibreLineDbarEnergyDensity_continuousOn _
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  have sm := integral_annRegion_split k₁₁.le h₁₂.le k₂₂.le
    ((complexFibreLineScalarEnergyDensity_continuousOn _
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  have q1 := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u
  have q2 := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u
  have m1 := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u
  have m2 := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u
  have qA : (nsAnn τ h₁ h₁₂ h₂).q
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  have mA : (nsAnn τ h₁ h₁₂ h₂).m
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  have e : ‖nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) -
        (nsAnn τ h₁ h₁₂ h₂).q
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))) +
      (‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 -
        (nsAnn τ h₁ h₁₂ h₂).m
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))) +
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 :=
    norm_sq_outΦ (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
  linear_combination e + hq + hm - qA - mA - q1 - q2 - m1 - m2 + sq + sm

set_option maxHeartbeats 4000000 in
/-- **Collar approximation.** On a collar annulus `[a, b]` there is `K > 0` such that for every
smooth `χ` and `η > 0` some smooth `f'` supported in the open collar has
`‖ρ_{ab} χ − ρ_{ab} f'‖ ≤ K ‖γ_{ab} (ρ_{ab} χ)‖ + η` (bounded trace lift and `nsAnn_hDa`). -/
theorem collar_approx {a b : ℝ} (ka : 4 * ‖τ.value‖ < a) (kab : a < b) (kb : b < 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (χ : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) (η : ℝ), 0 < η → ∃ f' : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
      (∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ()) (openAnnRegion a b) i →
        complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f') i z = 0 ∧
        complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f') i z = 0) ∧
      ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ) -
        ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb f')‖ ≤
        K * ‖γVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ))‖ + η := by
  obtain ⟨K, hK, hlift⟩ := exists_γVa_lift (1 / 2) (annLength_pos τ ka kab kb)
  refine ⟨K, hK, fun χ η hη => ?_⟩
  generalize annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ) = X
  obtain ⟨ℓ, hℓγ, hℓ⟩ := hlift (γVa _ _ X)
  have hw : γVa _ _ (X - ℓ) = 0 := by rw [map_sub, hℓγ, sub_self]
  have hcl := nsAnn_hDa B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb (X - ℓ) hw
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨_, ⟨f', hf's, rfl⟩, hd⟩ := hcl η hη
  refine ⟨f', hf's, ?_⟩
  have e : X - ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb f') =
      ℓ + ((X - ℓ) - ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb f')) := by
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm]
  linarith

set_option maxHeartbeats 2000000 in
/-- Restriction of `χ − u − v` to a collar where `v` vanishes. -/
theorem annRestr_graph_sub_sub_of {a b a' b' : ℝ} (ka : 4 * ‖τ.value‖ < a) (kab : a < b)
    (kb : b < 1 / 4) (ha' : a' < a) (hb' : b < b') (χ u v : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hvan : ∀ z : ℂ, a' < ‖z‖ → ‖z‖ < b' →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ v) (Sum.inr ()) z = 0) :
    annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (χ - u - v)) =
      annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ) -
        ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb u) := by
  rw [map_sub, map_sub, map_sub, map_sub,
    annRestr_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb u,
    annRestr_graph_eq_zero_of B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab kb ha' hb' v hvan,
    sub_zero]

set_option maxHeartbeats 2000000 in
/-- **The trace of a section on the inner collar** `[r₁, ρ₁]`, if it vanishes on `|z| = r₁` and
agrees with `f` on `|z| = ρ₁`, is bounded by the two-circle trace of `f`. -/
theorem norm_γVa_collar₁_le {r₁ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁) (χ f : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (h0 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ) (Sum.inr ())
      (cyl (Real.log r₁) θ) = 0)
    (h1 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ) (Sum.inr ()) (cyl (Real.log ρ₁) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) (cyl (Real.log ρ₁) θ)) :
    ‖γVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ))‖ ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ := by
  have e := norm_sq_nsForm_γ_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) χ
  have t1 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts k₁ k₁₁ (h₁₂.trans h₂)).c₁ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) χ = 0 := by
    ext n
    rw [traceSmooth_apply]
    exact traceCoord_eq_zero_of _ _ h0 n
  have t2 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts k₁ k₁₁ (h₁₂.trans h₂)).c₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) χ =
      traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f :=
    traceSmooth_eq_of_coeff _ Pt _ _ _ _ rfl rfl χ f h1
  have hX := annRestr_γ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ)
  have eT := norm_sq_nsForm_γ_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  rw [t1, t2, norm_zero] at e
  rw [hX]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e, eT]
  nlinarith [sq_nonneg ‖traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖]

set_option maxHeartbeats 2000000 in
/-- **The trace of a section on the outer collar** `[ρ₂, r₂]`. -/
theorem norm_γVa_collar₂_le {r₂ : ℝ} (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4) (χ f : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (h0 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ) (Sum.inr ())
      (cyl (Real.log r₂) θ) = 0)
    (h1 : ∀ θ, complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ χ) (Sum.inr ()) (cyl (Real.log ρ₂) θ) =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) (cyl (Real.log ρ₂) θ)) :
    ‖γVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ))‖ ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ := by
  have e := norm_sq_nsForm_γ_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ χ
  have t2 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts (h₁.trans h₁₂) k₂₂ k₂).c₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) χ = 0 := by
    ext n
    rw [traceSmooth_apply]
    exact traceCoord_eq_zero_of _ _ h0 n
  have t1 : traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts (h₁.trans h₁₂) k₂₂ k₂).c₁ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) χ =
      traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f :=
    traceSmooth_eq_of_coeff _ Pt _ _ _ _ rfl rfl χ f h1
  have hX := annRestr_γ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt χ)
  have eT := norm_sq_nsForm_γ_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  rw [t1, t2, norm_zero] at e
  rw [hX]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e, eT]
  nlinarith [sq_nonneg ‖traceSmooth (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖]

set_option maxHeartbeats 4000000 in
/-- **Assembly**: for `h` supported in `(r₁, r₂)` with the trace of `f`, the outside
restriction is bounded by the two collar restrictions plus the trace. -/
theorem norm_nsOutRestr_le_of {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁)
    (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4) (h f : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z = 0)
    (hγ : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f))
    {c₁ c₂ : ℝ}
    (hn₁ : ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)‖ ≤ c₁)
    (hn₂ : ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)‖ ≤ c₂) :
    ‖nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)‖ ≤
      c₁ + c₂ + ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ := by
  have hen := norm_sq_nsOutRestr_collars B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    k₁ k₁₁ k₂₂ k₂ h hsupp
  rw [hγ] at hen
  exact real_bound_of_split hen
    (norm_sq_Va (1 / 2) (Real.log (ρ₁ / r₁))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)))
    (norm_sq_Va (1 / 2) (Real.log (r₂ / ρ₂))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)))
    (norm_nonneg _) hn₁ (norm_nonneg _) hn₂ (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 40000000 in
/-- **The trace-small modification property `hMod`** for the flat-neck NS two-circle cut:
there is `C ≥ 0` such that every smooth `f` can be modified, for every `ε > 0`, into a smooth `g`
vanishing (coefficient and ∂̄-coefficient) on the closed annulus with
`‖ρo g − ρo f‖ ≤ C ‖γ f‖ + ε`. -/
theorem nsOut_hMod : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) (ε : ℝ), 0 < ε →
      ∃ g : ComplexFibreLineEnergySection
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
        (∀ z ∈ closedAnnRegion ρ₁ ρ₂,
          complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ g)
            (Sum.inr ()) z = 0 ∧
          complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ g)
            (Sum.inr ()) z = 0) ∧
        ‖nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt g) -
          nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ ≤
          C * ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ + ε := by
  have hτ0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  obtain ⟨r₁, k₁, k₁₁⟩ := exists_between h₁
  obtain ⟨r₂, k₂₂, k₂⟩ := exists_between h₂
  have hr₁0 : 0 < r₁ := by linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρ₂0 : 0 < ρ₂ := by linarith
  have hr₂0 : 0 < r₂ := by linarith
  obtain ⟨K₁, hK₁, hC₁⟩ := collar_approx B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
  obtain ⟨K₂, hK₂, hC₂⟩ := collar_approx B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
  refine ⟨K₁ + K₂ + 1, by positivity, fun f ε hε => ?_⟩
  obtain ⟨ζ, hζs, hζc, hζt, hζ1⟩ := exists_radial_cutoff hr₁0 k₁₁ h₁₂.le k₂₂
  have hTgt : openAnnRegion r₁ r₂ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
    (openAnnRegion_subset r₁ r₂).trans (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts
      k₁.le (k₁₁.trans (h₁₂.trans k₂₂)) k₂.le)
  have hT1 : openAnnRegion r₁ ρ₁ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
    (openAnnRegion_subset r₁ ρ₁).trans (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts
      k₁.le k₁₁ (h₁₂.trans h₂).le)
  have hT2 : openAnnRegion ρ₂ r₂ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
    (openAnnRegion_subset ρ₂ r₂).trans (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts
      (h₁.trans h₁₂).le k₂₂ k₂.le)
  have hζD := coe_chartCutoff (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
    ζ hζs hζc (hζt.trans hTgt)
  generalize chartCutoff (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
    ζ hζs hζc (hζt.trans hTgt) = ζD at hζD
  have hζ0 : ∀ z : ℂ, (‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) → ζ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have h' := hζt h
      rcases hz with hz | hz
      · exact absurd h'.1 (not_lt.mpr hz)
      · exact absurd h'.2 (not_lt.mpr hz)
  obtain ⟨χf, hEχ⟩ : ∃ χf : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A), complexFibreLineEnergySectionEquiv _ _ _ _ χf =
      cutSec _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) ζD :=
    ⟨_, LinearEquiv.apply_symm_apply _ _⟩
  have hcχ : ∀ z, complexFibreOriginalLineCoefficient _
      (complexFibreLineEnergySectionEquiv _ _ _ _ χf) (Sum.inr ()) z =
      (ζ z : ℂ) * complexFibreOriginalLineCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z := fun z => by
    rw [hEχ, coeff_cutSec_self, hζD]
  obtain ⟨f₁, hf₁s, hf₁n⟩ := hC₁ χf (ε / 2) (half_pos hε)
  obtain ⟨f₂, hf₂s, hf₂n⟩ := hC₂ χf (ε / 2) (half_pos hε)
  have f₁z : ∀ z : ℂ, ρ₁ ≤ ‖z‖ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₁)
        (Sum.inr ()) z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₁)
        (Sum.inr ()) z = 0 := fun z hz =>
    hf₁s _ z (by rw [regionPull_self hT1]; exact fun h => absurd h.2 (not_lt.mpr hz))
  have f₂z : ∀ z : ℂ, ‖z‖ ≤ ρ₂ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₂)
        (Sum.inr ()) z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f₂)
        (Sum.inr ()) z = 0 := fun z hz =>
    hf₂s _ z (by rw [regionPull_self hT2]; exact fun h => absurd h.1 (not_lt.mpr hz))
  obtain ⟨h, hh⟩ : ∃ h : ComplexFibreLineEnergySection
        (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A), h = χf - f₁ - f₂ := ⟨_, rfl⟩
  have hEh : complexFibreLineEnergySectionEquiv _ _ _ _ h =
      complexFibreLineEnergySectionEquiv _ _ _ _ χf - complexFibreLineEnergySectionEquiv _ _ _ _ f₁ -
        complexFibreLineEnergySectionEquiv _ _ _ _ f₂ := by rw [hh, map_sub, map_sub]
  have hcoef : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        (Sum.inr ()) z =
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        (Sum.inr ()) z := fun z h1 h2 => by
    rw [hEh, coeff_sub', coeff_sub', hcχ, (hζ1 z h1 h2).eq_of_nhds, (f₁z z h1).1, (f₂z z h2).1]
    simp
  have hdbar : ∀ z ∈ closedAnnRegion ρ₁ ρ₂,
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        (Sum.inr ()) z =
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ f)
        (Sum.inr ()) z := fun z hz => by
    have hzt := closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le h₁₂ h₂.le hz
    rw [hEh, dbarCoeff_sub', dbarCoeff_sub', hEχ,
      dbarCoeff_cutSec_self _ _ _ ζD hzt (by rw [hζD]; exact hζ1 z hz.1 hz.2), (f₁z z hz.1).2,
      (f₂z z hz.2).2, sub_zero, sub_zero]
  have hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ()) (openAnnRegion r₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ h)
        i z = 0 := by
    intro i z hz
    have a := cutSec_supp _ (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) ζD
      (by rw [hζD]; exact hζt) i z hz
    have b := hf₁s i z fun hm => hz (regionPull_mono
      (show openAnnRegion r₁ ρ₁ ⊆ openAnnRegion r₁ r₂ from
        fun w hw => ⟨hw.1, hw.2.trans (h₁₂.trans k₂₂)⟩) i hm)
    have c := hf₂s i z fun hm => hz (regionPull_mono
      (show openAnnRegion ρ₂ r₂ ⊆ openAnnRegion r₁ r₂ from
        fun w hw => ⟨(k₁₁.trans h₁₂).trans hw.1, hw.2⟩) i hm)
    rw [hEh, coeff_sub', coeff_sub', dbarCoeff_sub', dbarCoeff_sub', hEχ, a.1, a.2, b.1, b.2,
      c.1, c.2]
    simp
  refine ⟨f - h, fun z hz => ?_, ?_⟩
  · rw [map_sub, coeff_sub', dbarCoeff_sub', hcoef z hz.1 hz.2, hdbar z hz, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  -- the norm estimate
  have hgf : f - h - f = -h := by abel
  rw [← map_sub, ← map_sub, hgf, map_neg, map_neg, norm_neg]
  have hρ₁c : ∀ θ, ‖cyl (Real.log ρ₁) θ‖ = ρ₁ := fun θ => by rw [norm_cyl, Real.exp_log hρ₁0]
  have hρ₂c : ∀ θ, ‖cyl (Real.log ρ₂) θ‖ = ρ₂ := fun θ => by rw [norm_cyl, Real.exp_log hρ₂0]
  have hr₁c : ∀ θ, ‖cyl (Real.log r₁) θ‖ = r₁ := fun θ => by rw [norm_cyl, Real.exp_log hr₁0]
  have hr₂c : ∀ θ, ‖cyl (Real.log r₂) θ‖ = r₂ := fun θ => by rw [norm_cyl, Real.exp_log hr₂0]
  have hγ₁ := norm_γVa_collar₁_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ χf f
    (fun θ => by rw [hcχ, hζ0 _ (Or.inl (hr₁c θ).le)]; simp)
    (fun θ => by
      rw [hcχ, (hζ1 _ (hρ₁c θ).ge ((hρ₁c θ).le.trans h₁₂.le)).eq_of_nhds]; simp)
  have hγ₂ := norm_γVa_collar₂_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂₂ k₂ χf f
    (fun θ => by rw [hcχ, hζ0 _ (Or.inr (hr₂c θ).ge)]; simp)
    (fun θ => by
      rw [hcχ, (hζ1 _ (h₁₂.le.trans (hρ₂c θ).ge) (hρ₂c θ).le).eq_of_nhds]; simp)
  have hY₁ := annRestr_graph_sub_sub_of B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
    hr₁0 h₁₂ χf f₁ f₂ (fun z _ hz => (f₂z z hz.le).1)
  have hY₂ := annRestr_graph_sub_sub_of B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
    h₁₂ k₂ χf f₂ f₁ (fun z hz _ => (f₁z z hz.le).1)
  rw [sub_right_comm] at hY₂
  rw [← hh] at hY₁ hY₂
  have hn₁ : ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)‖ ≤
      K₁ * ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ + ε / 2 := by
    rw [hY₁]
    exact hf₁n.trans (add_le_add (mul_le_mul_of_nonneg_left hγ₁ hK₁.le) le_rfl)
  have hn₂ : ‖annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h)‖ ≤
      K₂ * ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ + ε / 2 := by
    rw [hY₂]
    exact hf₂n.trans (add_le_add (mul_le_mul_of_nonneg_left hγ₂ hK₂.le) le_rfl)
  have hγh : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) :=
    nsForm_γ_graph_eq_of B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ h f
      (traceSmooth_eq_of_coeff _ Pt _ _ _ _ rfl rfl h f fun θ =>
        hcoef _ (hρ₁c θ).ge ((hρ₁c θ).le.trans h₁₂.le))
      (traceSmooth_eq_of_coeff _ Pt _ _ _ _ rfl rfl h f fun θ =>
        hcoef _ (h₁₂.le.trans (hρ₂c θ).ge) (hρ₂c θ).le)
  refine (norm_nsOutRestr_le_of B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ h f
    hsupp hγh hn₁ hn₂).trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 1000000 in
/-- **`R = N_out + 2π • annulusDtNOp` for the flat-neck NS two-circle form, with no density
hypotheses** (`nsTwoCircle_R_eq_add_annulus_of_mod` with `hMod = nsOut_hMod`). -/
theorem nsTwoCircle_R_eq_add_annulus'' {μ : ℝ} (hμ : 0 < μ) :
    (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) := by
  obtain ⟨C, hC, hMod⟩ := nsOut_hMod B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  exact nsTwoCircle_R_eq_add_annulus_of_mod B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hC hMod hμ

end NS

end ArithCoh.Jorgenson.Gluing.CollarDtN
