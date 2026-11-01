module

public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionRegion
public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace
public import RequestProject.Jorgenson.Gluing.CollarDtNAnnulusPiece

/-!
# The annulus restriction of a smooth section and its localized energy (gluing route, B4b/B6)

For the flat-neck NS plumbing spin line (`plumbingSpinLineAtlas`, area `flatFibreSpinArea`,
metric `flatFibreSpinMetric`), the neck chart `Sum.inr ()` and an annulus
`ρ₁ < |z| ≤ ρ₂` inside the collar (`4|τ| ≤ ρ₁ < ρ₂ ≤ ¼`):

* `annTriple c f`: the shifted cylinder frame `G(s,θ) = cylFrame ½ F (s + c) θ` of the neck chart
  coefficient `F = chartRep f (Sum.inr ())` together with its explicit partials
  (`cylFrameS`, `cylFrameθ`), cut off to the neck strip so that it is **globally** real-linear in
  `f` (`annTriple_add`, `annTriple_smul`);
* `annTriple_cylAdm`: it is an admissible annulus section (`CylAdm`, hence in `cylSub`);
  `annSmooth : sections →ₗ[ℝ] cylSub ½ L` with `c = log ρ₁`, `L = log (ρ₂/ρ₁)`;
* **localized energy identity, no support hypothesis** (`annQ_eq`, `annM_eq`):

    `qVa (ΦVa (annSmooth f)) (ΦVa (annSmooth f)) = ∫ 1_{ρ₁<|z|≤ρ₂} H|∂̄F|² dx dy`,
    `mVa (ΦVa (annSmooth f)) (ΦVa (annSmooth f)) = ∫ 1_{ρ₁<|z|≤ρ₂} A H|F|² dx dy`,

  and by `CollarDtNRestrictionRegion` (`integral_region_*_le`, the partition of unity accounted
  for exactly) **annulus energy ≤ total energy** (`annQ_le`, `annM_le`):
  `qVa(ρa f) ≤ complexFibreIntegratedDbarEnergy f`, `mVa(ρa f) ≤ complexFibreIntegratedScalarEnergy f`.
  No hypothesis on the partition of unity is needed.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### Linearity of chart representatives on the chart target -/

section ChartRep

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) {z : ℂ}

theorem chartRep_eq_coeff (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    chartRep 𝔛 f j z = complexFibreOriginalLineCoefficient 𝔛 f j z :=
  (complexFibreOriginalLineCoefficient_eq_representative 𝔛 f j hz).symm

theorem chartRep_add_of_mem (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    chartRep 𝔛 (f + g) j z = chartRep 𝔛 f j z + chartRep 𝔛 g j z := by
  rw [chartRep_eq_coeff _ _ hz, chartRep_eq_coeff _ _ hz, chartRep_eq_coeff _ _ hz,
    complexFibreOriginalLineCoefficient_add]

theorem chartRep_smul_of_mem (a : ℂ) (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    chartRep 𝔛 (a • f) j z = a * chartRep 𝔛 f j z := by
  rw [chartRep_eq_coeff _ _ hz, chartRep_eq_coeff _ _ hz, complexFibreOriginalLineCoefficient_smul]

theorem differentiableAt_chartRep (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    DifferentiableAt ℝ (chartRep 𝔛 f j) z :=
  ((chartRep_contDiffOn 𝔛 f j).contDiffAt
    ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_chartRep_add (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    fderiv ℝ (chartRep 𝔛 (f + g) j) z = fderiv ℝ (chartRep 𝔛 f j) z + fderiv ℝ (chartRep 𝔛 g j) z := by
  have he : chartRep 𝔛 (f + g) j =ᶠ[𝓝 z] chartRep 𝔛 f j + chartRep 𝔛 g j :=
    Filter.eventually_of_mem ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hz)
      fun w hw => by rw [Pi.add_apply]; exact chartRep_add_of_mem f g j hw
  rw [he.fderiv_eq, fderiv_add (differentiableAt_chartRep f j hz) (differentiableAt_chartRep g j hz)]

theorem fderiv_chartRep_smul (a : ℂ) (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    fderiv ℝ (chartRep 𝔛 (a • f) j) z = a • fderiv ℝ (chartRep 𝔛 f j) z := by
  have he : chartRep 𝔛 (a • f) j =ᶠ[𝓝 z] a • chartRep 𝔛 f j :=
    Filter.eventually_of_mem ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hz)
      fun w hw => by rw [Pi.smul_apply, chartRep_smul_of_mem f j a hw, smul_eq_mul]
  rw [he.fderiv_eq, fderiv_const_smul (differentiableAt_chartRep f j hz) a]

end ChartRep

/-! ### Cylinder-frame algebra -/

section FrameAlg

variable {τ s θ : ℝ} {F F₁ F₂ : ℂ → ℂ}

theorem cylFrame_add (h : F (cyl s θ) = F₁ (cyl s θ) + F₂ (cyl s θ)) :
    cylFrame τ F s θ = cylFrame τ F₁ s θ + cylFrame τ F₂ s θ := by
  simp only [cylFrame, h]; ring

theorem cylFrame_smul (a : ℂ) (h : F (cyl s θ) = a * F₁ (cyl s θ)) :
    cylFrame τ F s θ = a * cylFrame τ F₁ s θ := by
  simp only [cylFrame, h]; ring

theorem cylFrameS_add (h : F (cyl s θ) = F₁ (cyl s θ) + F₂ (cyl s θ))
    (hd : fderiv ℝ F (cyl s θ) = fderiv ℝ F₁ (cyl s θ) + fderiv ℝ F₂ (cyl s θ)) :
    cylFrameS τ F s θ = cylFrameS τ F₁ s θ + cylFrameS τ F₂ s θ := by
  simp only [cylFrameS, cylFrame_add h, hd, ContinuousLinearMap.add_apply]; ring

theorem cylFrameS_smul (a : ℂ) (h : F (cyl s θ) = a * F₁ (cyl s θ))
    (hd : fderiv ℝ F (cyl s θ) = a • fderiv ℝ F₁ (cyl s θ)) :
    cylFrameS τ F s θ = a * cylFrameS τ F₁ s θ := by
  simp only [cylFrameS, cylFrame_smul a h, hd, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

theorem cylFrameθ_add (h : F (cyl s θ) = F₁ (cyl s θ) + F₂ (cyl s θ))
    (hd : fderiv ℝ F (cyl s θ) = fderiv ℝ F₁ (cyl s θ) + fderiv ℝ F₂ (cyl s θ)) :
    cylFrameθ τ F s θ = cylFrameθ τ F₁ s θ + cylFrameθ τ F₂ s θ := by
  simp only [cylFrameθ, cylFrame_add h, hd, ContinuousLinearMap.add_apply]; ring

theorem cylFrameθ_smul (a : ℂ) (h : F (cyl s θ) = a * F₁ (cyl s θ))
    (hd : fderiv ℝ F (cyl s θ) = a • fderiv ℝ F₁ (cyl s θ)) :
    cylFrameθ τ F s θ = a * cylFrameθ τ F₁ s θ := by
  simp only [cylFrameθ, cylFrame_smul a h, hd, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-- **Congruence for the regularity class** on the strip. -/
theorem CylinderC1.congr_strip {a b : ℝ} {G Gs Gθ G' Gs' Gθ' : ℝ → ℝ → ℂ}
    (h : CylinderC1 τ a b G Gs Gθ) (hG : ∀ s ∈ Ioo a b, ∀ θ, G' s θ = G s θ)
    (hGs : ∀ s ∈ Ioo a b, ∀ θ, Gs' s θ = Gs s θ) (hGθ : ∀ s ∈ Ioo a b, ∀ θ, Gθ' s θ = Gθ s θ) :
    CylinderC1 τ a b G' Gs' Gθ' where
  cont := h.cont.congr fun p hp => hG p.1 hp.1 p.2
  cont_s := h.cont_s.congr fun p hp => hGs p.1 hp.1 p.2
  cont_θ := h.cont_θ.congr fun p hp => hGθ p.1 hp.1 p.2
  deriv_s s hs θ := by
    rw [hGs s hs θ]
    refine (h.deriv_s s hs θ).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun s' hs' => hG s' hs' θ
  deriv_θ s hs θ := by
    rw [hGθ s hs θ, show G' s = G s from funext (hG s hs)]
    exact h.deriv_θ s hs θ
  twist s hs := by rw [hG s hs, hG s hs]; exact h.twist s hs

end FrameAlg

/-! ### The annulus triple of a section of the NS plumbing line -/

section Triple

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

/-- The neck strip `(log |τ|, 0)` of log-radii. -/
def neckStrip : Set ℝ := Ioo (Real.log ‖τ.value‖) 0

theorem cyl_mem_target_of_strip {s : ℝ} (hs : s ∈ neckStrip τ) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).target := by
  rw [plumbingSpinLineAtlas_neck_target]; exact cyl_mem_neck_of_strip τ hs θ

variable (c : ℝ)
  (f g : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

/-- The shifted cylinder frame, cut off to the neck strip. -/
def annG (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ neckStrip τ then
    cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ else 0

/-- Its `s`-partial. -/
def annGs (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ neckStrip τ then
    cylFrameS (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ else 0

/-- Its `θ`-partial. -/
def annGθ (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ neckStrip τ then
    cylFrameθ (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ else 0

/-- **The annulus triple** `(G, G_s, G_θ)` of a smooth section. -/
def annTriple : CylTriple :=
  (annG B τ S P e₁ e₂ he₁ he₂ hcharts c f, annGs B τ S P e₁ e₂ he₁ he₂ hcharts c f,
    annGθ B τ S P e₁ e₂ he₁ he₂ hcharts c f)

theorem annG_of_mem {s : ℝ} (hs : s + c ∈ neckStrip τ) (θ : ℝ) :
    annG B τ S P e₁ e₂ he₁ he₂ hcharts c f s θ =
      cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ := by
  simp [annG, hs]

theorem annGs_of_mem {s : ℝ} (hs : s + c ∈ neckStrip τ) (θ : ℝ) :
    annGs B τ S P e₁ e₂ he₁ he₂ hcharts c f s θ =
      cylFrameS (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ := by
  simp [annGs, hs]

theorem annGθ_of_mem {s : ℝ} (hs : s + c ∈ neckStrip τ) (θ : ℝ) :
    annGθ B τ S P e₁ e₂ he₁ he₂ hcharts c f s θ =
      cylFrameθ (1 / 2) (chartRep _ f (Sum.inr ())) (s + c) θ := by
  simp [annGθ, hs]

theorem annTriple_add :
    annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c (f + g) =
      annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c f + annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c g := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ neckStrip τ → ∀ θ,
      chartRep _ (f + g) (Sum.inr ()) (cyl (s + c) θ) =
        chartRep _ f (Sum.inr ()) (cyl (s + c) θ) + chartRep _ g (Sum.inr ()) (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep _ (f + g) (Sum.inr ())) (cyl (s + c) θ) =
        fderiv ℝ (chartRep _ f (Sum.inr ())) (cyl (s + c) θ) +
          fderiv ℝ (chartRep _ g (Sum.inr ())) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_add_of_mem f g _ (cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts hs θ),
      fderiv_chartRep_add f g _ (cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts hs θ)⟩
  simp only [annTriple, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;> simp only [Pi.add_apply, annG, annGs, annGθ] <;>
    split_ifs with hs
  · exact cylFrame_add (key hs θ).1
  · simp
  · exact cylFrameS_add (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_add (key hs θ).1 (key hs θ).2
  · simp

theorem annTriple_smul (a : ℂ) :
    annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c (a • f) =
      a • annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c f := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ neckStrip τ → ∀ θ,
      chartRep _ (a • f) (Sum.inr ()) (cyl (s + c) θ) =
        a * chartRep _ f (Sum.inr ()) (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep _ (a • f) (Sum.inr ())) (cyl (s + c) θ) =
        a • fderiv ℝ (chartRep _ f (Sum.inr ())) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_smul_of_mem f _ a (cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts hs θ),
      fderiv_chartRep_smul f _ a (cyl_mem_target_of_strip B τ S P e₁ e₂ he₁ he₂ hcharts hs θ)⟩
  simp only [annTriple, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;> simp only [Pi.smul_apply, smul_eq_mul, annG, annGs, annGθ] <;>
    split_ifs with hs
  · exact cylFrame_smul a (key hs θ).1
  · simp
  · exact cylFrameS_smul a (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_smul a (key hs θ).1 (key hs θ).2
  · simp

/-- **Regularity**: on the shifted neck strip the annulus triple is the shifted cylinder frame of
`cylinderC1_neck`. -/
theorem annTriple_cylinderC1 :
    CylinderC1 (1 / 2) (Real.log ‖τ.value‖ - c) (0 - c)
      (annG B τ S P e₁ e₂ he₁ he₂ hcharts c f) (annGs B τ S P e₁ e₂ he₁ he₂ hcharts c f)
      (annGθ B τ S P e₁ e₂ he₁ he₂ hcharts c f) := by
  have hm : ∀ s ∈ Ioo (Real.log ‖τ.value‖ - c) (0 - c), s + c ∈ neckStrip τ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ((cylinderC1_neck B τ S P e₁ e₂ he₁ he₂ hcharts f).shift c).congr_strip
    (fun s hs θ => annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts c f (hm s hs) θ)
    (fun s hs θ => annGs_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts c f (hm s hs) θ)
    (fun s hs θ => annGθ_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts c f (hm s hs) θ)

/-- **Admissibility**: if `[0, L] + c` lies in the neck strip, the annulus triple is in `cylSub`. -/
theorem annTriple_mem {L : ℝ} (hL : 0 ≤ L) (ha : Real.log ‖τ.value‖ < c) (hb : L + c < 0) :
    annTriple B τ S P e₁ e₂ he₁ he₂ hcharts c f ∈ cylSub (1 / 2) L :=
  mem_cylSub_iff.mpr ⟨Real.log ‖τ.value‖ - c, 0 - c, by linarith, by linarith, by linarith,
    by linarith, annTriple_cylinderC1 B τ S P e₁ e₂ he₁ he₂ hcharts c f⟩

end Triple

/-! ### Annular regions and the change of variables `z = e^{s+iθ}` -/

section Polar

/-- The half-open annulus `{r₁ < |z| ≤ r₂}`. -/
def annRegion (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ < ‖z‖} ∩ {z | ‖z‖ ≤ r₂}

/-- The open annulus `{r₁ < |z| < r₂}`. -/
def openAnnRegion (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ < ‖z‖} ∩ {z | ‖z‖ < r₂}

/-- The closed annulus `{r₁ ≤ |z| ≤ r₂}`. -/
def closedAnnRegion (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ ≤ ‖z‖} ∩ {z | ‖z‖ ≤ r₂}

theorem openAnnRegion_subset (r₁ r₂ : ℝ) : openAnnRegion r₁ r₂ ⊆ annRegion r₁ r₂ :=
  fun z hz => ⟨hz.1, le_of_lt (show ‖z‖ < r₂ from hz.2)⟩

theorem annRegion_subset_closed (r₁ r₂ : ℝ) : annRegion r₁ r₂ ⊆ closedAnnRegion r₁ r₂ :=
  fun z hz => ⟨le_of_lt (show r₁ < ‖z‖ from hz.1), hz.2⟩

theorem measurableSet_annRegion (r₁ r₂ : ℝ) : MeasurableSet (annRegion r₁ r₂) :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

theorem cyl_mem_annRegion_iff {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (s θ : ℝ) :
    cyl s θ ∈ annRegion r₁ r₂ ↔ s ∈ Ioc (Real.log r₁) (Real.log r₂) := by
  simp only [annRegion, mem_inter_iff, mem_setOf_eq, norm_cyl, mem_Ioc]
  rw [Real.log_lt_iff_lt_exp h₁, Real.le_log_iff_exp_le h₂]

theorem integrableOn_polar_annRegion {Ψ : ℂ → ℝ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (hc : ContinuousOn Ψ (closedAnnRegion r₁ r₂)) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • (annRegion r₁ r₂).indicator Ψ (Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-π) π) := by
  have hpc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have e : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p =>
        (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [e]; fun_prop
  set C : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc (-π) π
  set g : ℝ × ℝ → ℝ := fun p => p.1 • Ψ (Complex.polarCoord.symm p)
  have hg : ContinuousOn g C := by
    refine continuous_fst.continuousOn.smul (hc.comp hpc.continuousOn fun p hp => ?_)
    have h0 : 0 ≤ p.1 := le_trans h₁.le hp.1.1
    refine ⟨?_, ?_⟩ <;> simp only [mem_setOf_eq, Complex.norm_polarCoord_symm, abs_of_nonneg h0]
    · exact hp.1.1
    · exact hp.1.2
  have e : (fun p : ℝ × ℝ => p.1 • (annRegion r₁ r₂).indicator Ψ (Complex.polarCoord.symm p)) =
      (Complex.polarCoord.symm ⁻¹' annRegion r₁ r₂).indicator g := by
    funext p
    by_cases h : Complex.polarCoord.symm p ∈ annRegion r₁ r₂
    · rw [indicator_of_mem h, indicator_of_mem (show p ∈ _ from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ _ from h), smul_zero]
  rw [e]
  refine ((hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator
    ((measurableSet_annRegion r₁ r₂).preimage hpc.measurable)).of_forall_diff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  obtain ⟨⟨hp1, hp2⟩, hpC⟩ := hp
  refine indicator_of_notMem (fun h => hpC ⟨?_, ⟨le_of_lt hp2.1, le_of_lt hp2.2⟩⟩) _
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
  exact ⟨le_of_lt (hn ▸ h.1), hn ▸ h.2⟩

/-- **Change of variables on a half-open annulus.** -/
theorem integral_annRegion_cyl (Ψ : ℂ → ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hc : ContinuousOn Ψ (closedAnnRegion r₁ r₂)) :
    ∫ z, (annRegion r₁ r₂).indicator Ψ z =
      ∫ s in Ioc (Real.log r₁) (Real.log r₂), ∫ θ in -π..π, Real.exp s ^ 2 * Ψ (cyl s θ) := by
  have h₂ : 0 < r₂ := lt_of_lt_of_le h₁ hr
  rw [integral_cyl_eq _ (integrableOn_polar_annRegion h₁ hc)]
  have e : (fun s => ∫ θ in -π..π, Real.exp s ^ 2 * (annRegion r₁ r₂).indicator Ψ (cyl s θ)) =
      (Ioc (Real.log r₁) (Real.log r₂)).indicator
        (fun s => ∫ θ in -π..π, Real.exp s ^ 2 * Ψ (cyl s θ)) := by
    funext s
    by_cases hs : s ∈ Ioc (Real.log r₁) (Real.log r₂)
    · rw [indicator_of_mem hs]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only
      rw [indicator_of_mem ((cyl_mem_annRegion_iff h₁ h₂ s θ).mpr hs)]
    · rw [indicator_of_notMem hs]
      have : ∀ θ, Real.exp s ^ 2 * (annRegion r₁ r₂).indicator Ψ (cyl s θ) = 0 := fun θ => by
        rw [indicator_of_notMem (fun h => hs ((cyl_mem_annRegion_iff h₁ h₂ s θ).mp h)), mul_zero]
      simp only [this, intervalIntegral.integral_zero]
  rw [e, integral_indicator measurableSet_Ioc]

/-- Shift of a set integral over `(0, L]`. -/
theorem setIntegral_Ioc_shift (k : ℝ → ℝ) (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ s in Ioc 0 L, k (s + c) = ∫ s in Ioc c (L + c), k s := by
  rw [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_comp_add_right, zero_add,
    intervalIntegral.integral_of_le (by linarith)]

end Polar

/-! ### The localized energy identity -/

section Energy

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
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ ≤ ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ ≤ 1 / 4)
variable (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

include h₁ in
theorem ρ₁_pos : 0 < ρ₁ := by have := norm_pos_iff.mpr τ.nonzero; linarith

include h₁ h₁₂ h₂ in
theorem closedAnnRegion_subset_target :
    closedAnnRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
  fun _ hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts (le_trans h₁ hz.1) (le_trans hz.2 h₂)

include h₁ h₁₂ h₂ in
theorem annRegion_subset_target :
    annRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
  (annRegion_subset_closed ρ₁ ρ₂).trans
    (closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂)

include h₁ h₁₂ h₂ in
/-- Log-radii of the annulus are in the collar log-interval and in the neck strip. -/
theorem annLog_bounds {s : ℝ} (hs : s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂)) :
    Real.log (4 * ‖τ.value‖) ≤ s ∧ s ≤ Real.log (1 / 4) ∧ s ∈ neckStrip τ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hρ₁ := ρ₁_pos τ h₁
  have a1 : Real.log (4 * ‖τ.value‖) ≤ s :=
    le_trans (Real.log_le_log (by positivity) h₁) hs.1.le
  have a2 : s ≤ Real.log (1 / 4) := le_trans hs.2 (Real.log_le_log (by linarith) h₂)
  refine ⟨a1, a2, lt_of_lt_of_le (Real.log_lt_log ht (by linarith)) a1,
    lt_of_le_of_lt a2 (Real.log_neg (by norm_num) (by norm_num))⟩

include h₁ h₁₂ in
theorem annLength_add : Real.log (ρ₂ / ρ₁) + Real.log ρ₁ = Real.log ρ₂ := by
  have hρ₁ := ρ₁_pos τ h₁
  rw [Real.log_div (by linarith) hρ₁.ne']; ring

include h₁ h₁₂ in
theorem annLength_nonneg : 0 ≤ Real.log (ρ₂ / ρ₁) := by
  have hρ₁ := ρ₁_pos τ h₁
  exact Real.log_nonneg ((one_le_div hρ₁).mpr h₁₂.le)

include h₁ h₁₂ h₂ in
/-- `s ∈ (0, L]` maps into the neck strip under `s ↦ s + log ρ₁`. -/
theorem annShift_mem {s : ℝ} (hs : s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁))) :
    s + Real.log ρ₁ ∈ neckStrip τ := by
  have e := annLength_add τ h₁ h₁₂
  exact (annLog_bounds τ h₁ h₁₂ h₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2

include h₁ h₁₂ h₂ in
/-- **The annulus ∂̄-energy of the triple is the AtlasPort ∂̄-density integrated over the
annulus** `{ρ₁ < |z| ≤ ρ₂}` of the neck chart. -/
theorem annTriple_dbar_eq :
    1 / 4 * rectPair (Real.log (ρ₂ / ρ₁))
        (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f))
        (dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ())) z := by
  set F := chartRep _ f (Sum.inr ())
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrameS (1 / 2) F s θ + Complex.I *
    cylFrameθ (1 / 2) F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos τ h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineDbarEnergyDensity_continuousOn _ _ f _)).mono
      (closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineDbarEnergyDensity _ (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f
        (Sum.inr ()) (cyl s θ)) = 1 / 4 * k s := by
    intro s hs
    obtain ⟨b1, b2, b3⟩ := annLog_bounds τ h₁ h₁₂ h₂ hs
    have hG := cylinderC1_neck B τ S P e₁ e₂ he₁ he₂ hcharts f
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact flatCollar_dbarDensity_cyl B τ S P e₁ e₂ he₁ he₂ hcharts A f b1 b2
      (hG.deriv_s s b3 θ) (hG.deriv_θ s b3 θ)
  rw [setIntegral_congr_fun measurableSet_Ioc hR, integral_const_mul, rectPair_self]
  congr 1
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖dbarField (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f) s θ‖ ^ 2) =
      k (s + Real.log ρ₁) := by
    intro s hs
    have hm := annShift_mem τ h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖annGs B τ S P e₁ e₂ he₁ he₂ hcharts _ f s θ + Complex.I *
      annGθ B τ S P e₁ e₂ he₁ he₂ hcharts _ f s θ‖ ^ 2 = _
    rw [annGs_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ f hm,
      annGθ_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (annLength_nonneg τ h₁ h₁₂), annLength_add τ h₁ h₁₂]

include h₁ h₁₂ h₂ in
/-- **The annulus `L²` mass of the triple is the AtlasPort `L²` density integrated over the
annulus.** -/
theorem annTriple_mass_eq :
    1 * rectPair (Real.log (ρ₂ / ρ₁))
        (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f).1
        (annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f).1 =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ())) z := by
  set F := chartRep _ f (Sum.inr ())
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrame (1 / 2) F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos τ h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _)).mono
      (closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineScalarEnergyDensity _ (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ()) (cyl s θ)) = k s := by
    intro s hs
    obtain ⟨b1, b2, -⟩ := annLog_bounds τ h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact flatCollar_scalarDensity_cyl B τ S P e₁ e₂ he₁ he₂ hcharts A f b1 b2
  rw [setIntegral_congr_fun measurableSet_Ioc hR, one_mul, rectPair_self]
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖(annTriple B τ S P e₁ e₂ he₁ he₂ hcharts (Real.log ρ₁) f).1 s θ‖ ^ 2) =
      k (s + Real.log ρ₁) := by
    intro s hs
    have hm := annShift_mem τ h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖annG B τ S P e₁ e₂ he₁ he₂ hcharts _ f s θ‖ ^ 2 = _
    rw [annG_of_mem B τ S P e₁ e₂ he₁ he₂ hcharts _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (annLength_nonneg τ h₁ h₁₂), annLength_add τ h₁ h₁₂]

end Energy

end ArithCoh.Jorgenson.Gluing.CollarDtN
