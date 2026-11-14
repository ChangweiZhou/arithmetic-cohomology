module

public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionEnergy
public import RequestProject.Jorgenson.Gluing.CollarDtNTwoCircle
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The annulus restriction `ρa` on the completed AtlasPort graph (gluing route, B4b/B6)

For the flat-neck NS plumbing spin line and the two-circle cut `plumbingSpinTwoCircleCut`
(circles `|z| = ρ₁ < ρ₂`, `4|τ| < ρ₁`, `ρ₂ < ¼`), with `L = log (ρ₂/ρ₁)`:

* `annSmooth : sections →ₗ[ℝ] cylSub ½ L`: the shifted cylinder frame of the neck chart
  coefficient (`annTriple`, shift `log ρ₁`);
* `annSmooth_γ`: `γD (annSmooth f) = twoTrace (graph f)` (`traceCoord_eq_cylMode`);
* `annSmooth_q_le`, `annSmooth_m_le`: **annulus energy ≤ total energy** on smooth sections
  (`annTriple_dbar_eq`, `integral_region_dbarDensity_le`, …);
* `norm_annRestrSmooth_le`: `‖ΦVa (annSmooth f)‖ ≤ √(1 + K₁ + K₂) ‖graph f‖`;
* **`annRestr : Realify (complexFibreIntegratedGlobalGraph …) →L[ℝ] Va ½ L`**, the continuous
  extension (`LinearMap.extendOfNorm` along the dense smooth graph), `annRestr_graph`;
* on the completed graph (density + continuity): `annRestr_γ` (`γa`:
  `γVa (ρa u) = twoTrace u`), `annRestr_q_le` (`qVa (ρa u) (ρa u) ≤ q u u`),
  `annRestr_m_le` (`mVa (ρa u) (ρa u) ≤ ‖ι u‖²`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

/-- A circle's trace vanishes if the coefficient vanishes on the circle. -/
theorem traceCoord_eq_zero_of {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (c : NeckCircle 𝔛) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (h : ∀ θ, complexFibreOriginalLineCoefficient 𝔛 f c.j (cyl (Real.log c.r₀) θ) = 0) (n : ℤ) :
    traceCoord c f n = 0 := by
  rw [traceCoord, circleCoeff, show (fun θ => complexFibreOriginalLineCoefficient 𝔛 f c.j
    (cyl (Real.log c.r₀) θ)) = fun _ => 0 from funext h, fourierCoeffOn_zero_fun, mul_zero]

theorem continuous_diag_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] ℝ) : Continuous fun u => Q u u :=
  Q.continuous.clm_apply continuous_id

theorem log_mem_neckStrip (τ : Parameter) {r : ℝ} (h₁ : ‖τ.value‖ < r) (h₂ : r < 1) :
    Real.log r ∈ neckStrip τ :=
  ⟨Real.log_lt_log (norm_pos_iff.mpr τ.nonzero) h₁,
    Real.log_neg (lt_of_le_of_lt (norm_nonneg _) h₁) h₂⟩

section Map

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

include h₁ h₁₂ h₂ in
theorem annLength_pos : 0 < Real.log (ρ₂ / ρ₁) := by
  have hρ₁ := ρ₁_pos τ h₁.le
  exact Real.log_pos ((one_lt_div hρ₁).mpr h₁₂)

include h₁ h₁₂ h₂ in
theorem log_ρ₁_mem : Real.log ρ₁ ∈ neckStrip τ :=
  log_mem_neckStrip τ (by have := norm_pos_iff.mpr τ.nonzero; linarith) (by linarith)

include h₁ h₁₂ h₂ in
theorem log_ρ₂_mem : Real.log ρ₂ ∈ neckStrip τ :=
  log_mem_neckStrip τ (by have := norm_pos_iff.mpr τ.nonzero; linarith) (by linarith)

/-- **The annulus section of a smooth section**, as an element of `cylSub ½ L`. -/
def annSmooth :
    ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) →ₗ[ℝ]
      cylSub (1 / 2) (Real.log (ρ₂ / ρ₁)) where
  toFun f := ⟨annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁)
      (complexFibreLineEnergySectionEquiv _ _ _ _ f),
    annTriple_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ _ (annLength_nonneg τ h₁.le h₁₂)
      (log_ρ₁_mem τ h₁ h₁₂ h₂).1
      (by rw [annLength_add τ h₁.le h₁₂]; exact (log_ρ₂_mem τ h₁ h₁₂ h₂).2)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    exact annTriple_add B τ S P e₁ e₂ he₁ he₂ hcharts _ _ _
  map_smul' r f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul,
      annTriple_smul B τ S P e₁ e₂ he₁ he₂ hcharts, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem annSmooth_coe (f) :
    ((annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f : cylSub (1 / 2) _) : CylTriple) =
      annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := rfl

/-- The realified smooth graph map. -/
def graphReal :
    ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) →ₗ[ℝ]
      Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) where
  toFun f := Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f)
  map_add' f g := by
    rw [← graphOfSmoothLinear_apply, map_add]; rfl
  map_smul' r f := by
    rw [← graphOfSmoothLinear_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul]
    rfl

theorem graphReal_apply (f) :
    graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f =
      Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _ f) := rfl

theorem graphReal_denseRange : DenseRange (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :=
  graphOfSmoothLinear_denseRange Pt _ _

/-- The two-circle cut. -/
abbrev nsCut : TwoCircleCut (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂

/-- **`γa` on smooth sections**: the boundary traces of the annulus section are the two-circle
traces of the section. -/
theorem annSmooth_γ (f) :
    γD (1 / 2) (Real.log (ρ₂ / ρ₁)) (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f) =
      twoTrace Pt _ _ (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change Realify.up (trace0 _) = (twoTrace Pt _ _ _ _).fst
    rw [twoTrace_fst, graphReal_apply, neckTraceReal_ofSmooth]
    congr 1
    ext n
    change traceSeq (1 / 2) (annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f) 0 n =
      traceCoord (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ f n
    rw [traceCoord_eq_cylMode, traceSeq]
    congr 1
    unfold cylMode
    congr 1
    funext θ
    rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ f (by rw [zero_add]; exact log_ρ₁_mem τ h₁ h₁₂ h₂),
      zero_add]
    rfl
  · change Realify.up (traceL _) = (twoTrace Pt _ _ _ _).snd
    rw [twoTrace_snd, graphReal_apply, neckTraceReal_ofSmooth]
    congr 1
    ext n
    change traceSeq (1 / 2) (annG B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f)
        (Real.log (ρ₂ / ρ₁)) n =
      traceCoord (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ f n
    rw [traceCoord_eq_cylMode, traceSeq]
    congr 1
    unfold cylMode
    congr 1
    funext θ
    rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ f
      (by rw [annLength_add τ h₁.le h₁₂]; exact log_ρ₂_mem τ h₁ h₁₂ h₂),
      annLength_add τ h₁.le h₁₂]
    rfl

/-- **Annulus ∂̄-energy ≤ total ∂̄-energy** on smooth sections. -/
theorem annSmooth_q_le (f) :
    qVa (1 / 2) (Real.log (ρ₂ / ρ₁))
        (ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [qVa_ΦVa]
  change 1 / 4 * rectPair _ (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f))
    (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f)) ≤ _
  rw [annTriple_dbar_eq B τ S P e₁ e₂ he₁ he₂ hcharts A h₁.le h₁₂ h₂.le]
  exact integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le h₁₂ h₂.le)

/-- **Annulus `L²` mass ≤ total `L²` mass** on smooth sections. -/
theorem annSmooth_m_le (f) :
    mVa (1 / 2) (Real.log (ρ₂ / ρ₁))
        (ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [mVa_ΦVa]
  change 1 * rectPair _ (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f).1
    (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts _ f).1 ≤ _
  rw [annTriple_mass_eq B τ S P e₁ e₂ he₁ he₂ hcharts A h₁.le h₁₂ h₂.le]
  exact integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le h₁₂ h₂.le)

/-- The annulus restriction of smooth sections, valued in `Va`. -/
def annRestrSmooth :
    ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) →ₗ[ℝ]
      Va (1 / 2) (Real.log (ρ₂ / ρ₁)) :=
  (ΦVa _ _).comp (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)

/-- The bound constant `1 + K₁ + K₂`. -/
def annRestrConst : ℝ :=
  1 + (traceConst (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) +
    traceConst (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))

theorem annRestrConst_nonneg : 0 ≤ annRestrConst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ := by
  have := traceConst_nonneg (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
  have := traceConst_nonneg (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
  unfold annRestrConst; linarith

/-- **Boundedness in the graph norm**: `‖ρa f‖² ≤ (1 + K₁ + K₂) ‖graph f‖²`. -/
theorem norm_sq_annRestrSmooth_le (f) :
    ‖annRestrSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f‖ ^ 2 ≤
      annRestrConst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ *
        ‖graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f‖ ^ 2 := by
  have hq := annSmooth_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  have hm := annSmooth_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f
  have hγ := norm_sq_twoTrace_le Pt _ _ (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)
  have hg : ‖graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) +
      complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
    norm_sq_graphOfSmooth Pt _ _ f
  change ‖ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f)‖ ^ 2 ≤ _
  rw [norm_sq_Va, γVa_ΦVa, annSmooth_γ]
  unfold annRestrConst
  rw [hg] at hγ ⊢
  nlinarith

theorem norm_annRestrSmooth_le (f) :
    ‖annRestrSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f‖ ≤
      Real.sqrt (annRestrConst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) *
        ‖graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (annRestrSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f)),
    ← Real.sqrt_sq (norm_nonneg (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)),
    ← Real.sqrt_mul (annRestrConst_nonneg B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)]
  exact Real.sqrt_le_sqrt (norm_sq_annRestrSmooth_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f)

/-- **The annulus restriction `ρa` on the completed AtlasPort graph**, the continuous extension
of `f ↦ ΦVa (annSmooth f)`. -/
def annRestr :
    Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ]
      Va (1 / 2) (Real.log (ρ₂ / ρ₁)) :=
  (annRestrSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).extendOfNorm
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)

theorem annRestr_graph (f) :
    annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f) =
      ΦVa _ _ (annSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f) :=
  LinearMap.extendOfNorm_eq (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt)
    ⟨_, norm_annRestrSmooth_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂⟩ f

/-- The NS two-circle closed form (`plumbingSpinTwoCircleClosedForm` for the flat-neck data). -/
abbrev nsForm :=
  twoCircleClosedForm Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)

/-- **`γa`**: `γVa (ρa u) = twoTrace u` on the completed graph. -/
theorem annRestr_γ (u) :
    γVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ u := by
  refine (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt).induction_on u
    (isClosed_eq ((γVa _ _).continuous.comp (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).continuous)
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ.continuous) fun f => ?_
  rw [annRestr_graph, γVa_ΦVa, annSmooth_γ]
  rfl

/-- **Annulus energy ≤ total energy on the completed graph.** -/
theorem annRestr_q_le (u) :
    qVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) ≤
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q u u := by
  refine (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (qVa _ _)).comp
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).continuous)
      (continuous_diag_clm (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q)) fun f => ?_
  rw [annRestr_graph]
  refine (annSmooth_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f).symm

/-- **Annulus mass ≤ total mass on the completed graph.** -/
theorem annRestr_m_le (u) :
    mVa _ _ (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u)
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u) ≤
      ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι u‖ ^ 2 := by
  refine (graphReal_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (mVa _ _)).comp
        (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).continuous)
      ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι.continuous.norm.pow 2)) fun f => ?_
  rw [annRestr_graph]
  refine (annSmooth_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f).symm

end Map

end ArithCoh.Jorgenson.Gluing.CollarDtN
