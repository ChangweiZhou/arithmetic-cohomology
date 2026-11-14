module

public import RequestProject.Jorgenson.Gluing.OutsideHSCollar
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtNS

/-!
# Lower bound for the outside DtN form via the flat collars (B6 / `hdd`, T1)

On the NS fibre, the outside piece `nsOutside` contains the two flat collars
`C₁ = [r₁, ρ₁]`, `C₂ = [ρ₂, r₂]` (`4|τ| < r₁ < ρ₁`, `ρ₂ < r₂ < ¼`) of the neck chart, with their
annulus restrictions `annRestr` (`Va ½ ℓᵢ`, `ℓ₁ = log (ρ₁/r₁)`, `ℓ₂ = log (r₂/ρ₂)`).

* `collars_q_le_out`, `collars_m_le_out`: the collar energies are bounded by the outside energies
  `F.q − q_a ∘ ρa`, `‖ι‖² − m_a ∘ ρa` on the whole completed graph (pointwise nonnegativity of
  the densities, then density of smooth sections);
* the collar traces at the cut circles are the two-circle traces (definitionally);
* **`nsOutside_qt_lower_fst`**, **`nsOutside_qt_lower_snd`**: for every `x` in the outside form
  domain and `μ > 0`,
  `2π · ¼ lowR κ ν ℓ₁ · ⟪b_{(0,n,r)}, γ x⟫²/w_ν ≤ q_μ^{out}(x, x)` and
  `2π · ¼ lowL κ ν ℓ₂ · ⟪b_{(1,n,r)}, γ x⟫²/w_ν ≤ q_μ^{out}(x, x)` (`ν = n + ½`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section Abstract

variable {V B H Va : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]

/-- `q_μ^{out}(ρo u) = (F.q − q_a ∘ ρa) + μ (‖ι‖² − m_a ∘ ρa)` (abstract outside piece). -/
theorem outsideKerClosedForm_qt_outRestr (F : ClosedForm V B H) (Fa : KerClosedForm Va B)
    (ρa : V →L[ℝ] Va) (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u)
    (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2) (μ : ℝ) (u : V) :
    (outsideKerClosedForm F Fa ρa hq hm).qt μ (outRestr F Fa ρa hq hm u)
        (outRestr F Fa ρa hq hm u) =
      (F.q u u - Fa.q (ρa u) (ρa u)) + μ * (‖F.ι u‖ ^ 2 - Fa.m (ρa u) (ρa u)) := by
  rw [KerClosedForm.qt_apply]
  have h1 := outRestr_q_split F Fa ρa hq hm u u
  have h2 := outRestr_ι_split F Fa ρa hq hm u u
  rw [real_inner_self_eq_norm_sq] at h2
  change outQV F Fa ρa hq hm _ _ + μ * outMV F Fa ρa hq hm _ _ = _
  rw [h1, h2]
  ring

theorem real_aux_collars {Q1 M1 Q2 M2 Q M μ : ℝ} (hμ : 0 < μ) (cq : Q1 + Q2 ≤ Q)
    (cm : M1 + M2 ≤ M) (q1 : 0 ≤ Q1) (q2 : 0 ≤ Q2) (m1 : 0 ≤ M1) (m2 : 0 ≤ M2) :
    Q1 + μ * M1 ≤ Q + μ * M ∧ Q2 + μ * M2 ≤ Q + μ * M := by
  have a1 : M1 ≤ M := by linarith
  have a2 : M2 ≤ M := by linarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left a1 hμ.le],
    by nlinarith [mul_le_mul_of_nonneg_left a2 hμ.le]⟩

theorem inner_twoVec_snd_fst {φ ψ : TwoCircleTraceSpace} (h : φ.snd = ψ.fst) (n : ℤ) (r : Bool) :
    ⟪twoVec (1, n, r), φ⟫_ℝ = ⟪twoVec (0, n, r), ψ⟫_ℝ := by
  rw [inner_twoVec, inner_twoVec]
  simp only [twoComp, Fin.isValue, one_ne_zero, if_false, if_true]
  rw [h]

theorem inner_twoVec_fst_snd {φ ψ : TwoCircleTraceSpace} (h : φ.fst = ψ.snd) (n : ℤ) (r : Bool) :
    ⟪twoVec (0, n, r), φ⟫_ℝ = ⟪twoVec (1, n, r), ψ⟫_ℝ := by
  rw [inner_twoVec, inner_twoVec]
  simp only [twoComp, Fin.isValue, one_ne_zero, if_false, if_true]
  rw [h]

end Abstract

section OutsideLower

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
variable {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁) (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4)

set_option maxHeartbeats 2000000 in
/-- **Collar energies ≤ outside energy, on smooth sections.** -/
theorem collars_le_out_graph
    (u : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) :
    qVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
      qVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) ≤
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) -
        (nsAnn τ h₁ h₁₂ h₂).q
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) ∧
    mVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
      mVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 -
        (nsAnn τ h₁ h₁₂ h₂).m
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) := by
  have hr12 : r₁ < r₂ := k₁₁.trans (h₁₂.trans k₂₂)
  have hsub := annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le hr12 k₂.le
  have hcsub := closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le hr12 k₂.le
  have hq : ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z ≤
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) :=
    (integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion r₁ r₂) hsub).trans
      (le_of_eq (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u).symm)
  have hm : ∫ z, (annRegion r₁ r₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 :=
    (integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion r₁ r₂) hsub).trans
      (le_of_eq (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u).symm)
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
  have qA := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  have mA := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  constructor
  · change qVa _ _ _ _ + qVa _ _ _ _ ≤ _ - qVa _ _ _ _
    linarith
  · change mVa _ _ _ _ + mVa _ _ _ _ ≤ _ - mVa _ _ _ _
    linarith

set_option maxHeartbeats 2000000 in
/-- **Collar energies ≤ outside energy** on the completed graph. -/
theorem collars_le_out (u) :
    qVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u) +
      qVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u) ≤
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q u u -
        (nsAnn τ h₁ h₁₂ h₂).q
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) ∧
    mVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u) +
      mVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u) ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι u‖ ^ 2 -
        (nsAnn τ h₁ h₁₂ h₂).m
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) := by
  set ρc1 := annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
  set ρc2 := annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
  set ρa := annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  set F := nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
  set Fa := nsAnn τ h₁ h₁₂ h₂
  have cd : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (Q : W →L[ℝ] W →L[ℝ] ℝ) (ρ : E →L[ℝ] W), Continuous fun u => Q (ρ u) (ρ u) :=
    fun Q ρ => (continuous_diag_clm Q).comp ρ.continuous
  refine (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt).induction_on u
    ((isClosed_le ((cd _ ρc1).add (cd _ ρc2)) ((continuous_diag_clm F.q).sub (cd Fa.q ρa))).inter
      (isClosed_le ((cd _ ρc1).add (cd _ ρc2))
        ((F.ι.continuous.norm.pow 2).sub (cd Fa.m ρa))))
    fun f => collars_le_out_graph B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ f

/-- The trace of the collar `C₁` at its cut end is the trace at circle 1. -/
theorem collar₁_γ_snd (u) :
    (γVa (1 / 2) (Real.log (ρ₁ / r₁))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)).snd =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ u).fst := by
  rw [annRestr_γ]; rfl

/-- The trace of the collar `C₂` at its cut end is the trace at circle 2. -/
theorem collar₂_γ_fst (u) :
    (γVa (1 / 2) (Real.log (r₂ / ρ₂))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)).fst =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ u).snd := by
  rw [annRestr_γ]; rfl

set_option maxHeartbeats 1000000 in
/-- `q_μ^{out}(ρo u) = (F.q − q_a ∘ ρa) + μ (‖ι‖² − m_a ∘ ρa)`. -/
theorem nsOutside_qt_outRestr (μ : ℝ) (u) :
    (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) =
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q u u -
        (nsAnn τ h₁ h₁₂ h₂).q
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)) +
      μ * (‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι u‖ ^ 2 -
        (nsAnn τ h₁ h₁₂ h₂).m
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)) := by
  exact outsideKerClosedForm_qt_outRestr (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) μ u

include k₁ k₁₁ k₂₂ k₂ in
set_option maxHeartbeats 1000000 in
/-- **The outside form dominates the free-end collar forms on the graph.** -/
theorem nsOutside_qt_ge_collars {μ : ℝ} (hμ : 0 < μ) (u) :
    qVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u) +
      μ * mVa (1 / 2) (Real.log (ρ₁ / r₁))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u) ≤
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) ∧
    qVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u) +
      μ * mVa (1 / 2) (Real.log (r₂ / ρ₂))
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u) ≤
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) := by
  rw [nsOutside_qt_outRestr]
  obtain ⟨cq, cm⟩ := collars_le_out B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂ u
  exact real_aux_collars hμ cq cm (by rw [qVa_apply]; exact real_inner_self_nonneg)
    (by rw [qVa_apply]; exact real_inner_self_nonneg) (by rw [mVa_apply]; exact real_inner_self_nonneg)
    (by rw [mVa_apply]; exact real_inner_self_nonneg)

include k₁ k₁₁ k₂₂ k₂ in
/-- **The outside form dominates the free-end collar form at circle 1.** -/
theorem nsOutside_qt_lower_fst {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool)
    (x : OutV (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)) :
    2 * π * (1 / 4 * lowR (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2)
        (Real.log (ρ₁ / r₁))) *
        (⟪twoVec (0, n, r), (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ x⟫_ℝ ^ 2 /
          traceWeight ((n : ℝ) + 1 / 2)) ≤
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ x x := by
  have hL1 : 0 < Real.log (ρ₁ / r₁) := annLength_pos τ k₁ k₁₁ (h₁₂.trans h₂)
  refine (outRestr_denseRange _ _ _ _ _).induction_on x
    (isClosed_le (continuous_const.mul (((continuous_const.inner
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ.continuous).pow 2).div_const _))
      (continuous_diag_clm _)) fun u => ?_
  refine le_trans ?_ (nsOutside_qt_ge_collars B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    k₁ k₁₁ k₂₂ k₂ hμ u).1
  have hlow := collar_lower_snd (τ := 1 / 2) hL1 hμ n r
    (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)
  have hγ : ⟪twoVec (1, n, r), γVa (1 / 2) (Real.log (ρ₁ / r₁))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u)⟫_ℝ =
      ⟪twoVec (0, n, r), (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)⟫_ℝ := by
    exact inner_twoVec_snd_fst
      (collar₁_γ_snd B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ u) n r
  rw [hγ] at hlow
  exact hlow

include k₁ k₁₁ k₂₂ k₂ in
/-- **The outside form dominates the free-end collar form at circle 2.** -/
theorem nsOutside_qt_lower_snd {μ : ℝ} (hμ : 0 < μ) (n : ℤ) (r : Bool)
    (x : OutV (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (nsAnn τ h₁ h₁₂ h₂) (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)) :
    2 * π * (1 / 4 * lowL (collarKappa ((n : ℝ) + 1 / 2) μ) ((n : ℝ) + 1 / 2)
        (Real.log (r₂ / ρ₂))) *
        (⟪twoVec (1, n, r), (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ x⟫_ℝ ^ 2 /
          traceWeight ((n : ℝ) + 1 / 2)) ≤
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ x x := by
  have hL2 : 0 < Real.log (r₂ / ρ₂) := annLength_pos τ (h₁.trans h₁₂) k₂₂ k₂
  refine (outRestr_denseRange _ _ _ _ _).induction_on x
    (isClosed_le (continuous_const.mul (((continuous_const.inner
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ.continuous).pow 2).div_const _))
      (continuous_diag_clm _)) fun u => ?_
  refine le_trans ?_ (nsOutside_qt_ge_collars B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
    k₁ k₁₁ k₂₂ k₂ hμ u).2
  have hlow := collar_lower_fst (τ := 1 / 2) hL2 hμ n r
    (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)
  have hγ : ⟪twoVec (0, n, r), γVa (1 / 2) (Real.log (r₂ / ρ₂))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u)⟫_ℝ =
      ⟪twoVec (1, n, r), (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)⟫_ℝ := by
    exact inner_twoVec_fst_snd
      (collar₂_γ_fst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂₂ k₂ u) n r
  rw [hγ] at hlow
  exact hlow

end OutsideLower

end ArithCoh.Jorgenson.Gluing.CollarDtN
