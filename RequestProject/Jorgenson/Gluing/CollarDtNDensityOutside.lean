module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensity

/-!
# Reduction of the outside density `hDo` to a trace-small modification (gluing route, B6)

`hDo` (zero-trace elements of the outside space are limits of outside restrictions of smooth
sections vanishing on the closed annulus) is reduced to the **trace-small modification
property** `hMod`: there is a constant `C ≥ 0` such that every smooth section `f` can be modified,
for every `ε > 0`, into a smooth section `g` vanishing (coefficient and ∂̄-coefficient) on the
closed annulus of the neck chart with

  `‖ρo (graph g) − ρo (graph f)‖ ≤ C ‖γ (graph f)‖ + ε`.

* `outside_density_of_mod`: the abstract reduction (any `outsideKerClosedForm`, any dense
  linear parametrization of the graph);
* `nsOut_hDo_of_mod`: the NS two-circle instance;
* **`nsTwoCircle_R_eq_add_annulus_of_mod`**: `R = R_out + 2π • annulusDtNOp` from `hMod` alone
  (`hDa` is `nsAnn_hDa`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

section Abstract

variable {V B H Va : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
  (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)

theorem norm_outγV_le (x : OutV F Fa ρa hq hm) : ‖outγV F Fa ρa hq hm x‖ ≤ ‖x‖ := by
  have h := norm_sq_outV F Fa ρa hq hm x
  have h1 : 0 ≤ outQV F Fa ρa hq hm x x := by rw [outQV_apply]; exact real_inner_self_nonneg
  have h2 : 0 ≤ outMV F Fa ρa hq hm x x := by rw [outMV_apply]; exact real_inner_self_nonneg
  have : ‖outγV F Fa ρa hq hm x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Abstract reduction of the outside density to a trace-small modification.** -/
theorem outside_density_of_mod {M : Type*} (G : M → V) (hG : DenseRange G) (Good : M → Prop)
    {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ f ε, 0 < ε → ∃ g, Good g ∧
      ‖outRestr F Fa ρa hq hm (G g) - outRestr F Fa ρa hq hm (G f)‖ ≤ C * ‖F.γ (G f)‖ + ε)
    (w : OutV F Fa ρa hq hm) (hw : outγV F Fa ρa hq hm w = 0) :
    w ∈ closure {x | ∃ g, Good g ∧ outRestr F Fa ρa hq hm (G g) = x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set η := ε / (C + 3) with hη
  have hη0 : 0 < η := by positivity
  have hD : DenseRange (fun m => outRestr F Fa ρa hq hm (G m)) :=
    (outRestr_denseRange F Fa ρa hq hm).comp hG (outRestr F Fa ρa hq hm).continuous
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hD w η hη0
  rw [dist_eq_norm] at hf
  have hγ : ‖F.γ (G f)‖ < η := by
    have := norm_outγV_le F Fa ρa hq hm (outRestr F Fa ρa hq hm (G f) - w)
    rw [map_sub, outRestr_γ, hw, sub_zero, norm_sub_rev] at this
    linarith
  obtain ⟨g, hg, hgf⟩ := hMod f η hη0
  refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖w - outRestr F Fa ρa hq hm (G g)‖
      ≤ ‖w - outRestr F Fa ρa hq hm (G f)‖ +
          ‖outRestr F Fa ρa hq hm (G g) - outRestr F Fa ρa hq hm (G f)‖ := by
        rw [← norm_neg (outRestr F Fa ρa hq hm (G g) - _)]
        refine (norm_add_le _ _).trans_eq' ?_
        congr 1; abel
    _ ≤ η + (C * η + η) := by
        have : C * ‖F.γ (G f)‖ ≤ C * η := mul_le_mul_of_nonneg_left hγ.le hC
        linarith
    _ < ε := by
        have e : η * (C + 3) = ε := by rw [hη]; field_simp
        nlinarith

end Abstract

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

set_option maxHeartbeats 1000000 in
/-- **`hDo` from the trace-small modification property.** -/
theorem nsOut_hDo_of_mod {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ (f : ComplexFibreLineEnergySection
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
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ + ε)
    (w) (hw : (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ w = 0) :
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
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) = x} :=
  outside_density_of_mod (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)
    (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) _ hC hMod w hw

set_option maxHeartbeats 1000000 in
/-- **`R = N_out + 2π • annulusDtNOp` for the flat-neck NS two-circle form from the trace-small
modification property `hMod` alone** (`hDa` discharged by `nsAnn_hDa`, `hDo` by
`nsOut_hDo_of_mod`). -/
theorem nsTwoCircle_R_eq_add_annulus_of_mod {C : ℝ} (hC : 0 ≤ C)
    (hMod : ∀ (f : ComplexFibreLineEnergySection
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
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)‖ + ε)
    {μ : ℝ} (hμ : 0 < μ) :
    (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ +
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  nsTwoCircle_R_eq_add_annulus' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    (nsOut_hDo_of_mod B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hC hMod) hμ

end NS

end ArithCoh.Jorgenson.Gluing.CollarDtN
