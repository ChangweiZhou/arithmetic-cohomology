module

public import RequestProject.Jorgenson.Gluing.UniformGapNeck
public import RequestProject.Jorgenson.Gluing.UniformGapTrace
public import RequestProject.Jorgenson.Gluing.UniformGapAbstract

/-!
# The fibre gap via IMS localization; the uniform bounds (i)–(iii) on the fibre side (T6)

* `neckSet`: graph elements of smooth sections supported in the collar of the neck chart (the
  hypotheses of `collar_qt_eq_cylEnergy`);
* **`neck_poincare_closure`**: `(1/16) ‖ι u‖² ≤ q(u,u)` on the **closure** of `neckSet` in the
  form domain (the inequality is closed), for every `τ` with `16|τ| ≤ 1`;
* `FibreIMS F δ ε`: an IMS localization of the fibre form `F` into an exterior and a neck piece:
  maps `χ_out, χ_neck : V → V` with `‖ιu‖² = ‖ιχ_out u‖² + ‖ιχ_neck u‖²`,
  `q(χ_out u) + q(χ_neck u) ≤ q(u) + ε‖ιu‖²`, `χ_neck u ∈ closure neckSet`, and an exterior gap
  `δ ‖ιχ_out u‖² ≤ q(χ_out u)`;
* **`fibreForm_gap_of_IMS`**: then `(min (1/16) δ − ε) ‖ι u‖² ≤ q(u,u)`;
* **`fibreForm_uniformFormBounds`**: given IMS data with `δ ≥ δ_ext` and `ε ≤ ε₀`,
  `ε₀ < min (1/16) δ_ext`, the fibre form at every `τ` with `8|τ| ≤ ρ₁` satisfies
  `UniformFormBounds … (min (1/16) δ_ext − ε₀) 1 Γ` with **one** `Γ` for all `τ`.

The IMS data (the cutoff multiplication operators on the completed graph and their error
`ε = O(1/ℓ²)` on the long flat collar of length `ℓ ~ log(1/|τ|)`, and the exterior gap transplanted
from the base `h⁰ = 0`) are the remaining residual of (i).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff
open Set Filter Topology
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Gluing.NeckTrace

/-- The gap inequality is a closed condition. -/
theorem isClosed_gapSet {V B W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (F : ClosedForm V B W) (δ : ℝ) : IsClosed {u | δ * ‖F.ι u‖ ^ 2 ≤ F.q u u} :=
  isClosed_le (continuous_const.mul (F.ι.continuous.norm.pow 2))
    (F.q.continuous₂.comp (continuous_id.prodMk continuous_id))

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))

/-- Graph elements of smooth sections supported in the collar of the neck chart. -/
def neckSet : Set (Realify (complexFibreIntegratedGlobalGraph
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))) :=
  {u | ∃ f : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A),
    u = Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f) ∧
    (∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineDbarCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) ∧
    (∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineDbarCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0) ∧
    (∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineCoefficient _
          (complexFibreLineEnergySectionEquiv _ _ _ _ f) i z = 0) ∧
    (∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineCoefficient _
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ()) z = 0)}

variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

set_option maxHeartbeats 2000000 in
/-- **The neck gap on the closure of the collar-supported sections.** -/
theorem neck_poincare_closure (hτ : 16 * ‖τ.value‖ ≤ 1) {u}
    (hu : u ∈ closure (neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)) :
    1 / 16 * ‖(atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι u‖ ^ 2 ≤
      (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q u u := by
  set F := atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ
  refine closure_minimal (fun v hv => ?_) (isClosed_gapSet F (1 / 16)) hu
  obtain ⟨f, rfl, h1, h2, h3, h4⟩ := hv
  exact neck_poincare B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ hτ f h1 h2 h3 h4

/-- **IMS localization data** for a fibre closed form `F` (exterior + neck). -/
structure FibreIMS (δ ε : ℝ) : Prop where
  out : ∃ χo χn : Realify (complexFibreIntegratedGlobalGraph
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →
      Realify (complexFibreIntegratedGlobalGraph
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)),
    let F := atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ
    (∀ u, ‖F.ι u‖ ^ 2 = ‖F.ι (χo u)‖ ^ 2 + ‖F.ι (χn u)‖ ^ 2) ∧
    (∀ u, F.q (χo u) (χo u) + F.q (χn u) (χn u) ≤ F.q u u + ε * ‖F.ι u‖ ^ 2) ∧
    (∀ u, χn u ∈ closure (neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)) ∧
    (∀ u, δ * ‖F.ι (χo u)‖ ^ 2 ≤ F.q (χo u) (χo u))

set_option maxHeartbeats 2000000 in
/-- **The fibre gap from IMS data**: `(min (1/16) δ − ε) ‖ιu‖² ≤ q(u,u)`. -/
theorem gap_of_fibreIMS (hτ : 16 * ‖τ.value‖ ≤ 1) {δ ε : ℝ}
    (I : FibreIMS B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ δ ε) (u) :
    (min (1 / 16) δ - ε) *
        ‖(atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι u‖ ^ 2 ≤
      (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q u u := by
  obtain ⟨χo, χn, hm, hims, hn, ho⟩ := I.out
  set F := atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ
  refine ClosedForm_gap_of_localization F (Finset.univ : Finset (Fin 2))
    (fun i v => if i = 0 then ‖F.ι (χo v)‖ ^ 2 else ‖F.ι (χn v)‖ ^ 2)
    (fun i v => if i = 0 then F.q (χo v) (χo v) else F.q (χn v) (χn v))
    (fun v => by simp [Fin.sum_univ_two, hm v])
    (fun v => by simpa [Fin.sum_univ_two] using hims v) (fun i _ v => ?_) u
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (ho v)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (neck_poincare_closure B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ hτ (hn v))

end Fibre

/-! ### Assembly for the fibre family -/

section Assembly

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 2000000 in
/-- **Uniform bounds (i)–(iii) on the fibre side, modulo IMS data.** There is one `Γ` such that
for every `τ` with `8|τ| ≤ ρ₁` (`16|τ| ≤ 1` follows) carrying IMS data with exterior gap `≥ δe`
and error `≤ ε₀`, the fibre form satisfies `UniformFormBounds … (min (1/16) δe − ε₀) 1 Γ`. -/
theorem fibreForm_uniformFormBounds {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) (δe ε₀ : ℝ) :
    ∃ Γ : ℝ, ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ∀ {δ ε : ℝ}, δe ≤ δ → ε ≤ ε₀ →
      FibreIMS B τ S P e₁ e₂ he₁ he₂ hcharts A
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
        (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ
        (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).surj δ ε →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
        (min (1 / 16) δe - ε₀) 1 Γ := by
  obtain ⟨Γ, hΓ⟩ := fibreForm_trace_uniform B S hcharts A P e₁ e₂ he₁ he₂ hρ₁ h₁₂ h₂
  refine ⟨Γ, fun τ h₁ h8 δ ε hδ hε I => ⟨fun u => ?_, fibreForm_closed B S hcharts A P e₁ e₂
    he₁ he₂ τ h₁ h₁₂ h₂, hΓ τ h₁ h8⟩⟩
  have hτ : 16 * ‖τ.value‖ ≤ 1 := by linarith
  have h := gap_of_fibreIMS B τ S P e₁ e₂ he₁ he₂ hcharts A _ _ _ hτ I u
  have hmono : min (1 / 16) δe - ε₀ ≤ min (1 / 16) δ - ε := by
    have := min_le_min_left (1 / 16 : ℝ) hδ
    linarith
  exact (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)).trans h

end Assembly

end ArithCoh.Jorgenson.Gluing.UniformGap
