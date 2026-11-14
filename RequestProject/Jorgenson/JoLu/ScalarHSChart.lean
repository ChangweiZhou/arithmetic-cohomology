module

public import RequestProject.Jorgenson.Gluing.CappedHSDiag

/-!
# R3b, generic layer: flat collars of arbitrary twist `τ₀ ∈ [0, 1]`

`CappedHSChart` (the flat collar `FlatCollar`, restriction to the annulus model) is written
for the NS twist `½` with line metric `Hm = |z|`. The construction is generic in the twist:
here `TwCollar τ₀ Ar Hm` is a closed annulus `lo ≤ |z| ≤ hi` in the target of a chart `j` on which
`Ar = |z|⁻²` and `Hm = |z|^{2τ₀}`. For `τ₀ = ½` this is `FlatCollar`; for `τ₀ = 0` (unit metric) it
is the flat collar of the **scalar** Laplacian.

The only twist-dependent computations are the two density identities `tw_dbarDensity_cyl`,
`tw_scalarDensity_cyl` (cylinder frame `cylFrame τ₀`). Everything else is the verbatim
`CappedHSChart` with `½ ↦ τ₀`:

* `TwCollar.circle r`: the cut circle `|z| = r` (twist `τ₀`, collar `[lo, hi]`);
* `twTriple`, `twSmooth : sections →ₗ[ℝ] cylSub τ₀ (log (ρ₂/ρ₁))`, the localized energy identities
  `twTriple_dbar_eq`, `twTriple_mass_eq`;
* **`twRestr : Realify (graph) →L[ℝ] Va τ₀ L`** with `twRestr_graph_q_eq/_m_eq`, `twRestr_q_le`,
  `twRestr_m_le`, `twRestr_γ_fst/_snd`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **A flat collar of twist `τ₀`** of the chart `j`: the closed annulus `lo ≤ |z| ≤ hi` lies in
the chart target and there `Ar = |z|⁻²`, `Hm = |z|^{2τ₀}`. -/
structure TwCollar (τ₀ : ℝ) (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  j : 𝔛.ι
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  lt : lo < hi
  sub : annulus lo hi ⊆ (complexFibreLineFrameChart 𝔛 j).target
  area : ∀ z ∈ annulus lo hi, Ar.weight j z = (‖z‖ ^ 2)⁻¹
  metric : ∀ z ∈ annulus lo hi, Hm.weight j z = ‖z‖ ^ (2 * τ₀)
  τ_nonneg : 0 ≤ τ₀
  τ_le : τ₀ ≤ 1

variable {τ₀ : ℝ} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
  {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛} (C : TwCollar τ₀ Ar Hm)

namespace TwCollar

/-- The log-strip of the collar. -/
def strip : Set ℝ := Ioo (Real.log C.lo) (Real.log C.hi)

theorem hi_pos : 0 < C.hi := C.lo_pos.trans C.lt

theorem cyl_mem_target {s : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart 𝔛 C.j).target :=
  C.sub (cyl_mem_annulus C.lo_pos C.lt.le hs)

theorem cyl_mem_target_of_strip {s : ℝ} (hs : s ∈ C.strip) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart 𝔛 C.j).target :=
  C.cyl_mem_target ⟨hs.1.le, hs.2.le⟩ θ

/-- **The cut circle** `|z| = r` of the collar (twist `τ₀`, collar annulus `[lo, hi]`). -/
def circle (r : ℝ) (h₁ : C.lo < r) (h₂ : r < C.hi) : NeckCircle 𝔛 where
  j := C.j
  r₁ := C.lo
  r₀ := r
  r₂ := C.hi
  pos := C.lo_pos
  lt₁ := h₁
  lt₂ := h₂
  sub := C.sub
  τ := τ₀
  τ_nonneg := C.τ_nonneg
  τ_le := C.τ_le

theorem log_mem_strip {r : ℝ} (h₁ : C.lo < r) (h₂ : r < C.hi) : Real.log r ∈ C.strip :=
  ⟨Real.log_lt_log C.lo_pos h₁, Real.log_lt_log (C.lo_pos.trans h₁) h₂⟩

end TwCollar

/-! ### Energy densities on the flat collar -/

section Densities

variable (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

theorem tw_dbarDensity {z : ℂ} (hz : z ∈ annulus C.lo C.hi) :
    complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j z =
      ‖z‖ ^ (2 * τ₀) * ‖ArithCoh.Archimedean.localDbar (chartRep 𝔛 f C.j) z‖ ^ 2 := by
  rw [complexFibreLineDbarEnergyDensity, C.metric z hz,
    complexFibreOriginalLineDbarCoefficient_eq_representative _ f _ (C.sub hz),
    Complex.normSq_eq_norm_sq]
  rfl

theorem tw_scalarDensity {z : ℂ} (hz : z ∈ annulus C.lo C.hi) :
    complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j z =
      (‖z‖ ^ 2)⁻¹ * (‖z‖ ^ (2 * τ₀) * ‖chartRep 𝔛 f C.j z‖ ^ 2) := by
  rw [complexFibreLineScalarEnergyDensity, C.area z hz, C.metric z hz,
    complexFibreOriginalLineCoefficient_eq_representative _ f _ (C.sub hz),
    Complex.normSq_eq_norm_sq]
  rfl

/-- `|e^{s+iθ}|^{2τ₀} = (e^{τ₀ s})²`. -/
theorem norm_cyl_rpow (s θ : ℝ) : ‖cyl s θ‖ ^ (2 * τ₀) = Real.exp (τ₀ * s) ^ 2 := by
  rw [norm_cyl, ← Real.exp_mul, sq, ← Real.exp_add]
  congr 1; ring

/-- **∂̄-density = flat-cylinder density** on the collar (twist-`τ₀` frame). -/
theorem tw_dbarDensity_cyl {s θ : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) {gs gθ : ℂ}
    (hgs : HasDerivAt (fun s => cylFrame τ₀ (chartRep 𝔛 f C.j) s θ) gs s)
    (hgθ : HasDerivAt (fun θ => cylFrame τ₀ (chartRep 𝔛 f C.j) s θ) gθ θ) :
    Real.exp s ^ 2 * complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j (cyl s θ) =
      1 / 4 * ‖gs + Complex.I * gθ‖ ^ 2 := by
  have hz := cyl_mem_annulus (θ := θ) C.lo_pos C.lt.le hs
  rw [tw_dbarDensity C f hz,
    norm_sq_cylFrame_dbar (differentiableAt_chartRep f C.j (C.sub hz)) hgs hgθ, norm_cyl_rpow]
  ring

/-- **`L²` density = flat-cylinder density** on the collar. -/
theorem tw_scalarDensity_cyl {s θ : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) :
    Real.exp s ^ 2 * complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j (cyl s θ) =
      ‖cylFrame τ₀ (chartRep 𝔛 f C.j) s θ‖ ^ 2 := by
  have hz := cyl_mem_annulus (θ := θ) C.lo_pos C.lt.le hs
  rw [tw_scalarDensity C f hz, norm_sq_cylFrame, norm_cyl_rpow, norm_cyl]
  have := Real.exp_pos s
  field_simp

/-- The chart coefficient's twisted cylinder frame is `C¹` on the collar strip. -/
theorem tw_cylinderC1 :
    CylinderC1 τ₀ (Real.log C.lo) (Real.log C.hi) (cylFrame τ₀ (chartRep 𝔛 f C.j))
      (cylFrameS τ₀ (chartRep 𝔛 f C.j)) (cylFrameθ τ₀ (chartRep 𝔛 f C.j)) :=
  cylinderC1_cylFrame τ₀ (complexFibreLineFrameChart 𝔛 C.j).open_target
    ((chartRep_contDiffOn 𝔛 f C.j).of_le (by exact_mod_cast le_top))
    fun s hs θ => C.cyl_mem_target_of_strip hs θ

end Densities

/-! ### The annulus triple -/

section Triple

variable (c : ℝ) (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

/-- The shifted cylinder frame, cut off to the strip. -/
def twG (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrame τ₀ (chartRep 𝔛 f C.j) (s + c) θ else 0

def twGs (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrameS τ₀ (chartRep 𝔛 f C.j) (s + c) θ else 0

def twGθ (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrameθ τ₀ (chartRep 𝔛 f C.j) (s + c) θ else 0

/-- **The annulus triple** of a smooth section in the collar chart. -/
def twTriple : CylTriple := (twG C c f, twGs C c f, twGθ C c f)

theorem twG_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    twG C c f s θ = cylFrame τ₀ (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [twG, hs]

theorem twGs_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    twGs C c f s θ = cylFrameS τ₀ (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [twGs, hs]

theorem twGθ_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    twGθ C c f s θ = cylFrameθ τ₀ (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [twGθ, hs]

theorem twTriple_add : twTriple C c (f + g) = twTriple C c f + twTriple C c g := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ C.strip → ∀ θ,
      chartRep 𝔛 (f + g) C.j (cyl (s + c) θ) =
        chartRep 𝔛 f C.j (cyl (s + c) θ) + chartRep 𝔛 g C.j (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep 𝔛 (f + g) C.j) (cyl (s + c) θ) =
        fderiv ℝ (chartRep 𝔛 f C.j) (cyl (s + c) θ) +
          fderiv ℝ (chartRep 𝔛 g C.j) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_add_of_mem f g _ (C.cyl_mem_target_of_strip hs θ),
      fderiv_chartRep_add f g _ (C.cyl_mem_target_of_strip hs θ)⟩
  simp only [twTriple, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;> simp only [Pi.add_apply, twG, twGs, twGθ] <;>
    split_ifs with hs
  · exact cylFrame_add (key hs θ).1
  · simp
  · exact cylFrameS_add (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_add (key hs θ).1 (key hs θ).2
  · simp

theorem twTriple_smul (a : ℂ) : twTriple C c (a • f) = a • twTriple C c f := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ C.strip → ∀ θ,
      chartRep 𝔛 (a • f) C.j (cyl (s + c) θ) = a * chartRep 𝔛 f C.j (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep 𝔛 (a • f) C.j) (cyl (s + c) θ) =
        a • fderiv ℝ (chartRep 𝔛 f C.j) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_smul_of_mem f _ a (C.cyl_mem_target_of_strip hs θ),
      fderiv_chartRep_smul f _ a (C.cyl_mem_target_of_strip hs θ)⟩
  simp only [twTriple, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;>
    simp only [Pi.smul_apply, smul_eq_mul, twG, twGs, twGθ] <;> split_ifs with hs
  · exact cylFrame_smul a (key hs θ).1
  · simp
  · exact cylFrameS_smul a (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_smul a (key hs θ).1 (key hs θ).2
  · simp

theorem twTriple_cylinderC1 :
    CylinderC1 τ₀ (Real.log C.lo - c) (Real.log C.hi - c) (twG C c f) (twGs C c f)
      (twGθ C c f) := by
  have hm : ∀ s ∈ Ioo (Real.log C.lo - c) (Real.log C.hi - c), s + c ∈ C.strip := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ((tw_cylinderC1 C f).shift c).congr_strip
    (fun s hs θ => twG_of_mem C c f (hm s hs) θ)
    (fun s hs θ => twGs_of_mem C c f (hm s hs) θ)
    (fun s hs θ => twGθ_of_mem C c f (hm s hs) θ)

theorem twTriple_mem {L : ℝ} (hL : 0 ≤ L) (ha : Real.log C.lo < c) (hb : L + c < Real.log C.hi) :
    twTriple C c f ∈ cylSub τ₀ L :=
  mem_cylSub_iff.mpr ⟨Real.log C.lo - c, Real.log C.hi - c, by linarith, by linarith, by linarith,
    by linarith, twTriple_cylinderC1 C c f⟩

end Triple

/-! ### Localized energy identities on an annulus inside the collar -/

section Energy

variable {ρ₁ ρ₂ : ℝ} (h₁ : C.lo < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < C.hi)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

include h₁ in
theorem ρ₁_pos' : 0 < ρ₁ := C.lo_pos.trans h₁

include h₁ h₁₂ h₂ in
theorem tw_closedAnnRegion_subset :
    closedAnnRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  fun _ hz => C.sub ⟨h₁.le.trans hz.1, hz.2.trans h₂.le⟩

include h₁ h₁₂ h₂ in
theorem tw_annRegion_subset : annRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  (annRegion_subset_closed ρ₁ ρ₂).trans (tw_closedAnnRegion_subset C h₁ h₁₂ h₂)

include h₁ h₁₂ h₂ in
theorem tw_log_bounds {s : ℝ} (hs : s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂)) :
    s ∈ Icc (Real.log C.lo) (Real.log C.hi) ∧ s ∈ C.strip := by
  have hρ₁ := ρ₁_pos' C h₁
  have a1 : Real.log C.lo < s := lt_of_lt_of_le (Real.log_lt_log C.lo_pos h₁) hs.1.le
  have a2 : s < Real.log C.hi := lt_of_le_of_lt hs.2 (Real.log_lt_log (hρ₁.trans h₁₂) h₂)
  exact ⟨⟨a1.le, a2.le⟩, a1, a2⟩

include h₁ h₁₂ in
theorem tw_length_add : Real.log (ρ₂ / ρ₁) + Real.log ρ₁ = Real.log ρ₂ := by
  have hρ₁ := ρ₁_pos' C h₁
  rw [Real.log_div (by linarith) hρ₁.ne']; ring

include h₁ h₁₂ in
theorem tw_length_pos : 0 < Real.log (ρ₂ / ρ₁) := by
  have hρ₁ := ρ₁_pos' C h₁
  exact Real.log_pos ((one_lt_div hρ₁).mpr h₁₂)

include h₁ h₁₂ h₂ in
theorem tw_shift_mem {s : ℝ} (hs : s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁))) :
    s + Real.log ρ₁ ∈ C.strip := by
  have e := tw_length_add C h₁ h₁₂
  exact (tw_log_bounds C h₁ h₁₂ h₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

include h₁ h₁₂ h₂ in
/-- **Annulus ∂̄-energy of the triple = AtlasPort ∂̄-density over `{ρ₁ < |z| ≤ ρ₂}`.** -/
theorem twTriple_dbar_eq :
    1 / 4 * rectPair (Real.log (ρ₂ / ρ₁)) (dbarField (twTriple C (Real.log ρ₁) f))
        (dbarField (twTriple C (Real.log ρ₁) f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j) z := by
  set F := chartRep 𝔛 f C.j
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrameS τ₀ F s θ + Complex.I *
    cylFrameθ τ₀ F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos' C h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineDbarEnergyDensity_continuousOn _ _ f _)).mono
      (tw_closedAnnRegion_subset C h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j (cyl s θ)) = 1 / 4 * k s := by
    intro s hs
    obtain ⟨b1, b3⟩ := tw_log_bounds C h₁ h₁₂ h₂ hs
    have hG := tw_cylinderC1 C f
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact tw_dbarDensity_cyl C f b1 (hG.deriv_s s b3 θ) (hG.deriv_θ s b3 θ)
  rw [setIntegral_congr_fun measurableSet_Ioc hR, integral_const_mul, rectPair_self]
  congr 1
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖dbarField (twTriple C (Real.log ρ₁) f) s θ‖ ^ 2) = k (s + Real.log ρ₁) := by
    intro s hs
    have hm := tw_shift_mem C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖twGs C _ f s θ + Complex.I * twGθ C _ f s θ‖ ^ 2 = _
    rw [twGs_of_mem C _ f hm, twGθ_of_mem C _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (tw_length_pos C h₁ h₁₂).le, tw_length_add C h₁ h₁₂]

include h₁ h₁₂ h₂ in
/-- **Annulus `L²` mass of the triple = AtlasPort `L²` density over the annulus.** -/
theorem twTriple_mass_eq :
    1 * rectPair (Real.log (ρ₂ / ρ₁)) (twTriple C (Real.log ρ₁) f).1
        (twTriple C (Real.log ρ₁) f).1 =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j) z := by
  set F := chartRep 𝔛 f C.j
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrame τ₀ F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos' C h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _)).mono
      (tw_closedAnnRegion_subset C h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j (cyl s θ)) = k s := by
    intro s hs
    obtain ⟨b1, -⟩ := tw_log_bounds C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact tw_scalarDensity_cyl C f b1
  rw [setIntegral_congr_fun measurableSet_Ioc hR, one_mul, rectPair_self]
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖(twTriple C (Real.log ρ₁) f).1 s θ‖ ^ 2) = k (s + Real.log ρ₁) := by
    intro s hs
    have hm := tw_shift_mem C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖twG C _ f s θ‖ ^ 2 = _
    rw [twG_of_mem C _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (tw_length_pos C h₁ h₁₂).le, tw_length_add C h₁ h₁₂]

end Energy

/-! ### The restriction map -/

section Map

variable (Pt : ComplexFibreFiniteFramePartition 𝔛)
variable {ρ₁ ρ₂ : ℝ} (h₁ : C.lo < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < C.hi)

/-- **The annulus section of a smooth section**, in `cylSub τ₀ L`. -/
def twSmooth :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ] cylSub τ₀ (Real.log (ρ₂ / ρ₁)) where
  toFun f := ⟨twTriple C (Real.log ρ₁) (complexFibreLineEnergySectionEquiv _ _ _ _ f),
    twTriple_mem C _ _ (tw_length_pos C h₁ h₁₂).le (C.log_mem_strip h₁ (h₁₂.trans h₂)).1
      (by rw [tw_length_add C h₁ h₁₂]; exact (C.log_mem_strip (h₁.trans h₁₂) h₂).2)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    exact twTriple_add C _ _ _
  map_smul' r f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul, twTriple_smul C,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem twSmooth_coe (f) :
    ((twSmooth C Pt h₁ h₁₂ h₂ f : cylSub τ₀ _) : CylTriple) =
      twTriple C (Real.log ρ₁) (complexFibreLineEnergySectionEquiv _ _ _ _ f) := rfl

/-- **Boundary traces of the annulus section** at `s = 0`: the trace at the circle `ρ₁`. -/
theorem twSmooth_γ_fst (f) :
    (γD τ₀ (Real.log (ρ₂ / ρ₁)) (twSmooth C Pt h₁ h₁₂ h₂ f)).fst =
      Realify.up (traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f) := by
  change Realify.up (trace0 _) = _
  congr 1
  ext n
  change traceSeq τ₀ (twG C (Real.log ρ₁) _) 0 n =
    traceCoord (C.circle ρ₁ h₁ (h₁₂.trans h₂)) _ n
  rw [traceCoord_eq_cylMode, traceSeq]
  congr 1
  unfold cylMode
  congr 1
  funext θ
  rw [twG_of_mem C _ _ (by rw [zero_add]; exact C.log_mem_strip h₁ (h₁₂.trans h₂)), zero_add]
  rfl

/-- **Boundary traces of the annulus section** at `s = L`: the trace at the circle `ρ₂`. -/
theorem twSmooth_γ_snd (f) :
    (γD τ₀ (Real.log (ρ₂ / ρ₁)) (twSmooth C Pt h₁ h₁₂ h₂ f)).snd =
      Realify.up (traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f) := by
  change Realify.up (traceL _) = _
  congr 1
  ext n
  change traceSeq τ₀ (twG C (Real.log ρ₁) _) (Real.log (ρ₂ / ρ₁)) n =
    traceCoord (C.circle ρ₂ (h₁.trans h₁₂) h₂) _ n
  rw [traceCoord_eq_cylMode, traceSeq]
  congr 1
  unfold cylMode
  congr 1
  funext θ
  rw [twG_of_mem C _ _ (by rw [tw_length_add C h₁ h₁₂]; exact C.log_mem_strip (h₁.trans h₁₂) h₂),
    tw_length_add C h₁ h₁₂]
  rfl

theorem twSmooth_q_eq (f) :
    qVa τ₀ (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [qVa_ΦVa]
  change 1 / 4 * rectPair _ (dbarField (twTriple C _ _)) (dbarField (twTriple C _ _)) = _
  exact twTriple_dbar_eq C h₁ h₁₂ h₂ _

theorem twSmooth_m_eq (f) :
    mVa τ₀ (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [mVa_ΦVa]
  change 1 * rectPair _ (twTriple C _ _).1 (twTriple C _ _).1 = _
  exact twTriple_mass_eq C h₁ h₁₂ h₂ _

theorem twSmooth_q_le (f) :
    qVa τ₀ (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [twSmooth_q_eq]
  exact integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (tw_annRegion_subset C h₁ h₁₂ h₂)

theorem twSmooth_m_le (f) :
    mVa τ₀ (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [twSmooth_m_eq]
  exact integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (tw_annRegion_subset C h₁ h₁₂ h₂)

/-- The restriction of smooth sections, valued in `Va`. -/
def twRestrSmooth :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ] Va τ₀ (Real.log (ρ₂ / ρ₁)) :=
  (ΦVa _ _).comp (twSmooth C Pt h₁ h₁₂ h₂)

/-- The bound constant `1 + K₁ + K₂`. -/
def twRestrConst : ℝ :=
  1 + (traceConst (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm +
    traceConst (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm)

theorem twRestrConst_nonneg : 0 ≤ twRestrConst C Pt h₁ h₁₂ h₂ := by
  have := traceConst_nonneg (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm
  have := traceConst_nonneg (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm
  unfold twRestrConst; linarith

theorem norm_sq_fcRestrSmooth_le (f) :
    ‖twRestrSmooth C Pt h₁ h₁₂ h₂ f‖ ^ 2 ≤ twRestrConst C Pt h₁ h₁₂ h₂ * ‖gReal Pt f‖ ^ 2 := by
  have hq := twSmooth_q_le C Pt h₁ h₁₂ h₂ f
  have hm := twSmooth_m_le C Pt h₁ h₁₂ h₂ f
  have hg : ‖gReal Pt f‖ ^ 2 =
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ f) +
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) :=
    norm_sq_graphOfSmooth Pt _ _ f
  have t1 := norm_traceSmooth_le (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f
  have t2 := norm_traceSmooth_le (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f
  rw [graphOfSmoothLinear_apply] at t1 t2
  have hK1 := traceConst_nonneg (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm
  have hK2 := traceConst_nonneg (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm
  have hgn : ‖complexFibreIntegratedGlobalGraphOfSmooth 𝔛 Pt Ar Hm f‖ = ‖gReal Pt f‖ := rfl
  rw [hgn] at t1 t2
  have e1 : ‖traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f‖ ^ 2 ≤
      traceConst (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm * ‖gReal Pt f‖ ^ 2 := by
    calc _ ≤ (Real.sqrt (traceConst (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm) *
          ‖gReal Pt f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hK1]
  have e2 : ‖traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f‖ ^ 2 ≤
      traceConst (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm * ‖gReal Pt f‖ ^ 2 := by
    calc _ ≤ (Real.sqrt (traceConst (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm) *
          ‖gReal Pt f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hK2]
  change ‖ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f)‖ ^ 2 ≤ _
  rw [norm_sq_Va, γVa_ΦVa, WithLp.prod_norm_sq_eq_of_L2, twSmooth_γ_fst, twSmooth_γ_snd]
  have u1 : ‖(Realify.up (traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f) :
      CircleTraceSpace)‖ = ‖traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f‖ := rfl
  have u2 : ‖(Realify.up (traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f) :
      CircleTraceSpace)‖ = ‖traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f‖ := rfl
  rw [u1, u2]
  unfold twRestrConst
  rw [hg] at e1 e2 ⊢
  nlinarith

theorem norm_fcRestrSmooth_le (f) :
    ‖twRestrSmooth C Pt h₁ h₁₂ h₂ f‖ ≤
      Real.sqrt (twRestrConst C Pt h₁ h₁₂ h₂) * ‖gReal Pt f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (twRestrSmooth C Pt h₁ h₁₂ h₂ f)),
    ← Real.sqrt_sq (norm_nonneg (gReal Pt f)), ← Real.sqrt_mul (twRestrConst_nonneg C Pt h₁ h₁₂ h₂)]
  exact Real.sqrt_le_sqrt (norm_sq_fcRestrSmooth_le C Pt h₁ h₁₂ h₂ f)

/-- **The annulus restriction on the completed graph.** -/
def twRestr :
    Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ]
      Va τ₀ (Real.log (ρ₂ / ρ₁)) :=
  (twRestrSmooth C Pt h₁ h₁₂ h₂).extendOfNorm (gReal Pt)

theorem twRestr_graph (f) :
    twRestr C Pt h₁ h₁₂ h₂ (gReal Pt f) = ΦVa _ _ (twSmooth C Pt h₁ h₁₂ h₂ f) :=
  LinearMap.extendOfNorm_eq (gReal_denseRange Pt) ⟨_, norm_fcRestrSmooth_le C Pt h₁ h₁₂ h₂⟩ f

theorem twRestr_graph_q_eq (f) :
    qVa τ₀ (Real.log (ρ₂ / ρ₁)) (twRestr C Pt h₁ h₁₂ h₂ (gReal Pt f))
        (twRestr C Pt h₁ h₁₂ h₂ (gReal Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [twRestr_graph]; exact twSmooth_q_eq C Pt h₁ h₁₂ h₂ f

theorem twRestr_graph_m_eq (f) :
    mVa τ₀ (Real.log (ρ₂ / ρ₁)) (twRestr C Pt h₁ h₁₂ h₂ (gReal Pt f))
        (twRestr C Pt h₁ h₁₂ h₂ (gReal Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [twRestr_graph]; exact twSmooth_m_eq C Pt h₁ h₁₂ h₂ f

/-- **The trace of the annulus restriction at `s = 0`** is the circle trace at `ρ₁`. -/
theorem twRestr_γ_fst (u) :
    (γVa _ _ (twRestr C Pt h₁ h₁₂ h₂ u)).fst =
      neckTraceReal (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq ((ContinuousLinearMap.fst ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((γVa _ _).continuous.comp (twRestr C Pt h₁ h₁₂ h₂).continuous)))
      (neckTraceReal _ Pt Ar Hm).continuous) fun f => ?_
  rw [twRestr_graph, γVa_ΦVa, twSmooth_γ_fst, gReal_apply, neckTraceReal_ofSmooth]

/-- **The trace of the annulus restriction at `s = L`** is the circle trace at `ρ₂`. -/
theorem twRestr_γ_snd (u) :
    (γVa _ _ (twRestr C Pt h₁ h₁₂ h₂ u)).snd =
      neckTraceReal (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq ((ContinuousLinearMap.snd ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((γVa _ _).continuous.comp (twRestr C Pt h₁ h₁₂ h₂).continuous)))
      (neckTraceReal _ Pt Ar Hm).continuous) fun f => ?_
  rw [twRestr_graph, γVa_ΦVa, twSmooth_γ_snd, gReal_apply, neckTraceReal_ofSmooth]

variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

/-- **Annulus energy ≤ total energy** on the completed graph (any AtlasPort closed form). -/
theorem twRestr_q_le (u) :
    qVa _ _ (twRestr C Pt h₁ h₁₂ h₂ u) (twRestr C Pt h₁ h₁₂ h₂ u) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q u u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (qVa _ _)).comp (twRestr C Pt h₁ h₁₂ h₂).continuous)
      (continuous_diag_clm (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q)) fun f => ?_
  rw [twRestr_graph]
  refine (twSmooth_q_le C Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f).symm

/-- **Annulus mass ≤ total mass** on the completed graph. -/
theorem twRestr_m_le (u) :
    mVa _ _ (twRestr C Pt h₁ h₁₂ h₂ u) (twRestr C Pt h₁ h₁₂ h₂ u) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι u‖ ^ 2 := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (mVa _ _)).comp (twRestr C Pt h₁ h₁₂ h₂).continuous)
      ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι.continuous.norm.pow 2)) fun f => ?_
  rw [twRestr_graph]
  refine (twSmooth_m_le C Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f).symm

end Map

end ArithCoh.Jorgenson.JoLu.ScalarHS
