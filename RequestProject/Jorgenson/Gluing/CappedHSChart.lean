module

public import RequestProject.Jorgenson.Gluing.OutsideHS

/-!
# Flat collars in an arbitrary chart: restriction to the annulus model (B6 / T2, generic layer)

The T1 machinery for the NS fibre (`CollarDtNRestrictionEnergy`, `CollarDtNRestrictionMap`) is
written for the neck chart of the plumbing spin line. Here the same constructions are made for
an **arbitrary** line atlas `𝔛` (partition `Pt`, area `Ar`, line metric `Hm`) and a chart `j`
carrying a **flat collar** (`FlatCollar`): a closed annulus `lo ≤ |z| ≤ hi` in the chart target on
which `Ar = |z|⁻²` and `Hm = |z|` (the `(dz)^{1/2}`-normalized flat-cylinder data, NS frame).

* `FlatCollar.circle r`: the cut circle `|z| = r` (`lo < r < hi`, twist `½`, collar `[lo, hi]`);
* `fcTriple`: the shifted NS cylinder frame of the chart coefficient (cut off to the strip);
* for an annulus `lo < ρ₁ < ρ₂ < hi`: `fcSmooth : sections →ₗ[ℝ] cylSub ½ (log (ρ₂/ρ₁))` with
  `fcSmooth_γ` (the boundary traces are the circle traces at `ρ₁`, `ρ₂`), the **localized energy
  identities** `fcTriple_dbar_eq`, `fcTriple_mass_eq`, and
* **`fcRestr : Realify (graph) →L[ℝ] Va ½ L`**, the continuous extension, with
  `fcRestr_graph_q_eq/_m_eq` (exact annulus energies of smooth sections), `fcRestr_q_le`,
  `fcRestr_m_le` (annulus energy ≤ total energy, on the completed graph) and the trace identities
  `fcRestr_γ_fst/_snd`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **A flat collar** of the chart `j`: the closed annulus `lo ≤ |z| ≤ hi` lies in the chart
target and there `Ar = |z|⁻²`, `Hm = |z|`. -/
structure FlatCollar (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  j : 𝔛.ι
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  lt : lo < hi
  sub : annulus lo hi ⊆ (complexFibreLineFrameChart 𝔛 j).target
  area : ∀ z ∈ annulus lo hi, Ar.weight j z = (‖z‖ ^ 2)⁻¹
  metric : ∀ z ∈ annulus lo hi, Hm.weight j z = ‖z‖

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (C : FlatCollar Ar Hm)

namespace FlatCollar

/-- The log-strip of the collar. -/
def strip : Set ℝ := Ioo (Real.log C.lo) (Real.log C.hi)

theorem hi_pos : 0 < C.hi := C.lo_pos.trans C.lt

theorem cyl_mem_target {s : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart 𝔛 C.j).target :=
  C.sub (cyl_mem_annulus C.lo_pos C.lt.le hs)

theorem cyl_mem_target_of_strip {s : ℝ} (hs : s ∈ C.strip) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart 𝔛 C.j).target :=
  C.cyl_mem_target ⟨hs.1.le, hs.2.le⟩ θ

/-- **The cut circle** `|z| = r` of the collar (twist `½`, collar annulus `[lo, hi]`). -/
def circle (r : ℝ) (h₁ : C.lo < r) (h₂ : r < C.hi) : NeckCircle 𝔛 where
  j := C.j
  r₁ := C.lo
  r₀ := r
  r₂ := C.hi
  pos := C.lo_pos
  lt₁ := h₁
  lt₂ := h₂
  sub := C.sub
  τ := 1 / 2
  τ_nonneg := by norm_num
  τ_le := by norm_num

theorem log_mem_strip {r : ℝ} (h₁ : C.lo < r) (h₂ : r < C.hi) : Real.log r ∈ C.strip :=
  ⟨Real.log_lt_log C.lo_pos h₁, Real.log_lt_log (C.lo_pos.trans h₁) h₂⟩

end FlatCollar

/-! ### Energy densities on the flat collar -/

section Densities

variable (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

theorem fc_dbarDensity {z : ℂ} (hz : z ∈ annulus C.lo C.hi) :
    complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j z =
      ‖z‖ * ‖ArithCoh.Archimedean.localDbar (chartRep 𝔛 f C.j) z‖ ^ 2 := by
  rw [complexFibreLineDbarEnergyDensity, C.metric z hz,
    complexFibreOriginalLineDbarCoefficient_eq_representative _ f _ (C.sub hz),
    Complex.normSq_eq_norm_sq]
  rfl

theorem fc_scalarDensity {z : ℂ} (hz : z ∈ annulus C.lo C.hi) :
    complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j z =
      ‖z‖⁻¹ * ‖chartRep 𝔛 f C.j z‖ ^ 2 := by
  have hz0 : 0 < ‖z‖ := C.lo_pos.trans_le hz.1
  rw [complexFibreLineScalarEnergyDensity, C.area z hz, C.metric z hz,
    complexFibreOriginalLineCoefficient_eq_representative _ f _ (C.sub hz),
    Complex.normSq_eq_norm_sq]
  change (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖chartRep _ f C.j z‖ ^ 2) = _
  field_simp

theorem exp_half_sq (s : ℝ) : Real.exp (1 / 2 * s) ^ 2 = Real.exp s := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **∂̄-density = flat-cylinder density** on the collar (NS frame). -/
theorem fc_dbarDensity_cyl {s θ : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) {gs gθ : ℂ}
    (hgs : HasDerivAt (fun s => cylFrame (1 / 2) (chartRep 𝔛 f C.j) s θ) gs s)
    (hgθ : HasDerivAt (fun θ => cylFrame (1 / 2) (chartRep 𝔛 f C.j) s θ) gθ θ) :
    Real.exp s ^ 2 * complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j (cyl s θ) =
      1 / 4 * ‖gs + Complex.I * gθ‖ ^ 2 := by
  have hz := cyl_mem_annulus (θ := θ) C.lo_pos C.lt.le hs
  rw [fc_dbarDensity C f hz,
    norm_sq_cylFrame_dbar (differentiableAt_chartRep f C.j (C.sub hz)) hgs hgθ, norm_cyl,
    exp_half_sq]
  ring

/-- **`L²` density = flat-cylinder density** on the collar. -/
theorem fc_scalarDensity_cyl {s θ : ℝ} (hs : s ∈ Icc (Real.log C.lo) (Real.log C.hi)) :
    Real.exp s ^ 2 * complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j (cyl s θ) =
      ‖cylFrame (1 / 2) (chartRep 𝔛 f C.j) s θ‖ ^ 2 := by
  have hz := cyl_mem_annulus (θ := θ) C.lo_pos C.lt.le hs
  rw [fc_scalarDensity C f hz, norm_sq_cylFrame, norm_cyl, exp_half_sq]
  have := Real.exp_pos s
  field_simp

/-- The chart coefficient's NS cylinder frame is `C¹` on the collar strip. -/
theorem fc_cylinderC1 :
    CylinderC1 (1 / 2) (Real.log C.lo) (Real.log C.hi) (cylFrame (1 / 2) (chartRep 𝔛 f C.j))
      (cylFrameS (1 / 2) (chartRep 𝔛 f C.j)) (cylFrameθ (1 / 2) (chartRep 𝔛 f C.j)) :=
  cylinderC1_cylFrame (1 / 2) (complexFibreLineFrameChart 𝔛 C.j).open_target
    ((chartRep_contDiffOn 𝔛 f C.j).of_le (by exact_mod_cast le_top))
    fun s hs θ => C.cyl_mem_target_of_strip hs θ

end Densities

/-! ### The annulus triple -/

section Triple

variable (c : ℝ) (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

/-- The shifted cylinder frame, cut off to the strip. -/
def fcG (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrame (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ else 0

def fcGs (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrameS (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ else 0

def fcGθ (s θ : ℝ) : ℂ := by
  classical
  exact if s + c ∈ C.strip then cylFrameθ (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ else 0

/-- **The annulus triple** of a smooth section in the collar chart. -/
def fcTriple : CylTriple := (fcG C c f, fcGs C c f, fcGθ C c f)

theorem fcG_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    fcG C c f s θ = cylFrame (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [fcG, hs]

theorem fcGs_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    fcGs C c f s θ = cylFrameS (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [fcGs, hs]

theorem fcGθ_of_mem {s : ℝ} (hs : s + c ∈ C.strip) (θ : ℝ) :
    fcGθ C c f s θ = cylFrameθ (1 / 2) (chartRep 𝔛 f C.j) (s + c) θ := by
  simp [fcGθ, hs]

theorem fcTriple_add : fcTriple C c (f + g) = fcTriple C c f + fcTriple C c g := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ C.strip → ∀ θ,
      chartRep 𝔛 (f + g) C.j (cyl (s + c) θ) =
        chartRep 𝔛 f C.j (cyl (s + c) θ) + chartRep 𝔛 g C.j (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep 𝔛 (f + g) C.j) (cyl (s + c) θ) =
        fderiv ℝ (chartRep 𝔛 f C.j) (cyl (s + c) θ) +
          fderiv ℝ (chartRep 𝔛 g C.j) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_add_of_mem f g _ (C.cyl_mem_target_of_strip hs θ),
      fderiv_chartRep_add f g _ (C.cyl_mem_target_of_strip hs θ)⟩
  simp only [fcTriple, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;> simp only [Pi.add_apply, fcG, fcGs, fcGθ] <;>
    split_ifs with hs
  · exact cylFrame_add (key hs θ).1
  · simp
  · exact cylFrameS_add (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_add (key hs θ).1 (key hs θ).2
  · simp

theorem fcTriple_smul (a : ℂ) : fcTriple C c (a • f) = a • fcTriple C c f := by
  classical
  have key : ∀ {s : ℝ}, s + c ∈ C.strip → ∀ θ,
      chartRep 𝔛 (a • f) C.j (cyl (s + c) θ) = a * chartRep 𝔛 f C.j (cyl (s + c) θ) ∧
      fderiv ℝ (chartRep 𝔛 (a • f) C.j) (cyl (s + c) θ) =
        a • fderiv ℝ (chartRep 𝔛 f C.j) (cyl (s + c) θ) := fun hs θ =>
    ⟨chartRep_smul_of_mem f _ a (C.cyl_mem_target_of_strip hs θ),
      fderiv_chartRep_smul f _ a (C.cyl_mem_target_of_strip hs θ)⟩
  simp only [fcTriple, Prod.smul_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext s θ <;>
    simp only [Pi.smul_apply, smul_eq_mul, fcG, fcGs, fcGθ] <;> split_ifs with hs
  · exact cylFrame_smul a (key hs θ).1
  · simp
  · exact cylFrameS_smul a (key hs θ).1 (key hs θ).2
  · simp
  · exact cylFrameθ_smul a (key hs θ).1 (key hs θ).2
  · simp

theorem fcTriple_cylinderC1 :
    CylinderC1 (1 / 2) (Real.log C.lo - c) (Real.log C.hi - c) (fcG C c f) (fcGs C c f)
      (fcGθ C c f) := by
  have hm : ∀ s ∈ Ioo (Real.log C.lo - c) (Real.log C.hi - c), s + c ∈ C.strip := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ((fc_cylinderC1 C f).shift c).congr_strip
    (fun s hs θ => fcG_of_mem C c f (hm s hs) θ)
    (fun s hs θ => fcGs_of_mem C c f (hm s hs) θ)
    (fun s hs θ => fcGθ_of_mem C c f (hm s hs) θ)

theorem fcTriple_mem {L : ℝ} (hL : 0 ≤ L) (ha : Real.log C.lo < c) (hb : L + c < Real.log C.hi) :
    fcTriple C c f ∈ cylSub (1 / 2) L :=
  mem_cylSub_iff.mpr ⟨Real.log C.lo - c, Real.log C.hi - c, by linarith, by linarith, by linarith,
    by linarith, fcTriple_cylinderC1 C c f⟩

end Triple

/-! ### Localized energy identities on an annulus inside the collar -/

section Energy

variable {ρ₁ ρ₂ : ℝ} (h₁ : C.lo < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < C.hi)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

include h₁ in
theorem ρ₁_pos' : 0 < ρ₁ := C.lo_pos.trans h₁

include h₁ h₁₂ h₂ in
theorem fc_closedAnnRegion_subset :
    closedAnnRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  fun _ hz => C.sub ⟨h₁.le.trans hz.1, hz.2.trans h₂.le⟩

include h₁ h₁₂ h₂ in
theorem fc_annRegion_subset : annRegion ρ₁ ρ₂ ⊆ (complexFibreLineFrameChart 𝔛 C.j).target :=
  (annRegion_subset_closed ρ₁ ρ₂).trans (fc_closedAnnRegion_subset C h₁ h₁₂ h₂)

include h₁ h₁₂ h₂ in
theorem fc_log_bounds {s : ℝ} (hs : s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂)) :
    s ∈ Icc (Real.log C.lo) (Real.log C.hi) ∧ s ∈ C.strip := by
  have hρ₁ := ρ₁_pos' C h₁
  have a1 : Real.log C.lo < s := lt_of_lt_of_le (Real.log_lt_log C.lo_pos h₁) hs.1.le
  have a2 : s < Real.log C.hi := lt_of_le_of_lt hs.2 (Real.log_lt_log (hρ₁.trans h₁₂) h₂)
  exact ⟨⟨a1.le, a2.le⟩, a1, a2⟩

include h₁ h₁₂ in
theorem fc_length_add : Real.log (ρ₂ / ρ₁) + Real.log ρ₁ = Real.log ρ₂ := by
  have hρ₁ := ρ₁_pos' C h₁
  rw [Real.log_div (by linarith) hρ₁.ne']; ring

include h₁ h₁₂ in
theorem fc_length_pos : 0 < Real.log (ρ₂ / ρ₁) := by
  have hρ₁ := ρ₁_pos' C h₁
  exact Real.log_pos ((one_lt_div hρ₁).mpr h₁₂)

include h₁ h₁₂ h₂ in
theorem fc_shift_mem {s : ℝ} (hs : s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁))) :
    s + Real.log ρ₁ ∈ C.strip := by
  have e := fc_length_add C h₁ h₁₂
  exact (fc_log_bounds C h₁ h₁₂ h₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

include h₁ h₁₂ h₂ in
/-- **Annulus ∂̄-energy of the triple = AtlasPort ∂̄-density over `{ρ₁ < |z| ≤ ρ₂}`.** -/
theorem fcTriple_dbar_eq :
    1 / 4 * rectPair (Real.log (ρ₂ / ρ₁)) (dbarField (fcTriple C (Real.log ρ₁) f))
        (dbarField (fcTriple C (Real.log ρ₁) f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j) z := by
  set F := chartRep 𝔛 f C.j
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrameS (1 / 2) F s θ + Complex.I *
    cylFrameθ (1 / 2) F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos' C h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineDbarEnergyDensity_continuousOn _ _ f _)).mono
      (fc_closedAnnRegion_subset C h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineDbarEnergyDensity 𝔛 Hm f C.j (cyl s θ)) = 1 / 4 * k s := by
    intro s hs
    obtain ⟨b1, b3⟩ := fc_log_bounds C h₁ h₁₂ h₂ hs
    have hG := fc_cylinderC1 C f
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact fc_dbarDensity_cyl C f b1 (hG.deriv_s s b3 θ) (hG.deriv_θ s b3 θ)
  rw [setIntegral_congr_fun measurableSet_Ioc hR, integral_const_mul, rectPair_self]
  congr 1
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖dbarField (fcTriple C (Real.log ρ₁) f) s θ‖ ^ 2) = k (s + Real.log ρ₁) := by
    intro s hs
    have hm := fc_shift_mem C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖fcGs C _ f s θ + Complex.I * fcGθ C _ f s θ‖ ^ 2 = _
    rw [fcGs_of_mem C _ f hm, fcGθ_of_mem C _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (fc_length_pos C h₁ h₁₂).le, fc_length_add C h₁ h₁₂]

include h₁ h₁₂ h₂ in
/-- **Annulus `L²` mass of the triple = AtlasPort `L²` density over the annulus.** -/
theorem fcTriple_mass_eq :
    1 * rectPair (Real.log (ρ₂ / ρ₁)) (fcTriple C (Real.log ρ₁) f).1
        (fcTriple C (Real.log ρ₁) f).1 =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j) z := by
  set F := chartRep 𝔛 f C.j
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrame (1 / 2) F s θ‖ ^ 2
  have hρ₁ := ρ₁_pos' C h₁
  rw [integral_annRegion_cyl _ hρ₁ h₁₂.le
    (((complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _)).mono
      (fc_closedAnnRegion_subset C h₁ h₁₂ h₂))]
  have hR : ∀ s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂), (∫ θ in -π..π, Real.exp s ^ 2 *
      complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f C.j (cyl s θ)) = k s := by
    intro s hs
    obtain ⟨b1, -⟩ := fc_log_bounds C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact fc_scalarDensity_cyl C f b1
  rw [setIntegral_congr_fun measurableSet_Ioc hR, one_mul, rectPair_self]
  have hL : ∀ s ∈ Ioc 0 (Real.log (ρ₂ / ρ₁)), (∫ θ in -π..π,
      ‖(fcTriple C (Real.log ρ₁) f).1 s θ‖ ^ 2) = k (s + Real.log ρ₁) := by
    intro s hs
    have hm := fc_shift_mem C h₁ h₁₂ h₂ hs
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change ‖fcG C _ f s θ‖ ^ 2 = _
    rw [fcG_of_mem C _ f hm]
  rw [setIntegral_congr_fun measurableSet_Ioc hL,
    setIntegral_Ioc_shift k _ (fc_length_pos C h₁ h₁₂).le, fc_length_add C h₁ h₁₂]

end Energy

/-! ### The restriction map -/

section Map

variable (Pt : ComplexFibreFiniteFramePartition 𝔛)
variable {ρ₁ ρ₂ : ℝ} (h₁ : C.lo < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < C.hi)

/-- The realified smooth graph map (any line atlas). -/
def gReal :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ]
      Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) where
  toFun f := Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 Pt Ar Hm f)
  map_add' f g := by
    rw [← graphOfSmoothLinear_apply, map_add]; rfl
  map_smul' r f := by
    rw [← graphOfSmoothLinear_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul]
    rfl

theorem gReal_apply (f) :
    gReal Pt f = Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 Pt Ar Hm f) := rfl

theorem gReal_denseRange : DenseRange (gReal (Ar := Ar) (Hm := Hm) Pt) :=
  graphOfSmoothLinear_denseRange Pt _ _

/-- **The annulus section of a smooth section**, in `cylSub ½ L`. -/
def fcSmooth :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ] cylSub (1 / 2) (Real.log (ρ₂ / ρ₁)) where
  toFun f := ⟨fcTriple C (Real.log ρ₁) (complexFibreLineEnergySectionEquiv _ _ _ _ f),
    fcTriple_mem C _ _ (fc_length_pos C h₁ h₁₂).le (C.log_mem_strip h₁ (h₁₂.trans h₂)).1
      (by rw [fc_length_add C h₁ h₁₂]; exact (C.log_mem_strip (h₁.trans h₁₂) h₂).2)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    exact fcTriple_add C _ _ _
  map_smul' r f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f, map_smul, fcTriple_smul C,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem fcSmooth_coe (f) :
    ((fcSmooth C Pt h₁ h₁₂ h₂ f : cylSub (1 / 2) _) : CylTriple) =
      fcTriple C (Real.log ρ₁) (complexFibreLineEnergySectionEquiv _ _ _ _ f) := rfl

/-- **Boundary traces of the annulus section** at `s = 0`: the trace at the circle `ρ₁`. -/
theorem fcSmooth_γ_fst (f) :
    (γD (1 / 2) (Real.log (ρ₂ / ρ₁)) (fcSmooth C Pt h₁ h₁₂ h₂ f)).fst =
      Realify.up (traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f) := by
  change Realify.up (trace0 _) = _
  congr 1
  ext n
  change traceSeq (1 / 2) (fcG C (Real.log ρ₁) _) 0 n =
    traceCoord (C.circle ρ₁ h₁ (h₁₂.trans h₂)) _ n
  rw [traceCoord_eq_cylMode, traceSeq]
  congr 1
  unfold cylMode
  congr 1
  funext θ
  rw [fcG_of_mem C _ _ (by rw [zero_add]; exact C.log_mem_strip h₁ (h₁₂.trans h₂)), zero_add]
  rfl

/-- **Boundary traces of the annulus section** at `s = L`: the trace at the circle `ρ₂`. -/
theorem fcSmooth_γ_snd (f) :
    (γD (1 / 2) (Real.log (ρ₂ / ρ₁)) (fcSmooth C Pt h₁ h₁₂ h₂ f)).snd =
      Realify.up (traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f) := by
  change Realify.up (traceL _) = _
  congr 1
  ext n
  change traceSeq (1 / 2) (fcG C (Real.log ρ₁) _) (Real.log (ρ₂ / ρ₁)) n =
    traceCoord (C.circle ρ₂ (h₁.trans h₁₂) h₂) _ n
  rw [traceCoord_eq_cylMode, traceSeq]
  congr 1
  unfold cylMode
  congr 1
  funext θ
  rw [fcG_of_mem C _ _ (by rw [fc_length_add C h₁ h₁₂]; exact C.log_mem_strip (h₁.trans h₁₂) h₂),
    fc_length_add C h₁ h₁₂]
  rfl

theorem fcSmooth_q_eq (f) :
    qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [qVa_ΦVa]
  change 1 / 4 * rectPair _ (dbarField (fcTriple C _ _)) (dbarField (fcTriple C _ _)) = _
  exact fcTriple_dbar_eq C h₁ h₁₂ h₂ _

theorem fcSmooth_m_eq (f) :
    mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [mVa_ΦVa]
  change 1 * rectPair _ (fcTriple C _ _).1 (fcTriple C _ _).1 = _
  exact fcTriple_mass_eq C h₁ h₁₂ h₂ _

theorem fcSmooth_q_le (f) :
    qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedDbarEnergy 𝔛 Pt Hm (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [fcSmooth_q_eq]
  exact integral_region_dbarDensity_le Pt _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (fc_annRegion_subset C h₁ h₁₂ h₂)

theorem fcSmooth_m_le (f) :
    mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f))
        (ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f)) ≤
      complexFibreIntegratedScalarEnergy 𝔛 Pt Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) := by
  rw [fcSmooth_m_eq]
  exact integral_region_scalarDensity_le Pt _ _ _ _ (measurableSet_annRegion ρ₁ ρ₂)
    (fc_annRegion_subset C h₁ h₁₂ h₂)

/-- The restriction of smooth sections, valued in `Va`. -/
def fcRestrSmooth :
    ComplexFibreLineEnergySection 𝔛 Pt Ar Hm →ₗ[ℝ] Va (1 / 2) (Real.log (ρ₂ / ρ₁)) :=
  (ΦVa _ _).comp (fcSmooth C Pt h₁ h₁₂ h₂)

/-- The bound constant `1 + K₁ + K₂`. -/
def fcRestrConst : ℝ :=
  1 + (traceConst (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm +
    traceConst (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm)

theorem fcRestrConst_nonneg : 0 ≤ fcRestrConst C Pt h₁ h₁₂ h₂ := by
  have := traceConst_nonneg (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm
  have := traceConst_nonneg (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm
  unfold fcRestrConst; linarith

theorem norm_sq_fcRestrSmooth_le (f) :
    ‖fcRestrSmooth C Pt h₁ h₁₂ h₂ f‖ ^ 2 ≤ fcRestrConst C Pt h₁ h₁₂ h₂ * ‖gReal Pt f‖ ^ 2 := by
  have hq := fcSmooth_q_le C Pt h₁ h₁₂ h₂ f
  have hm := fcSmooth_m_le C Pt h₁ h₁₂ h₂ f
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
  change ‖ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f)‖ ^ 2 ≤ _
  rw [norm_sq_Va, γVa_ΦVa, WithLp.prod_norm_sq_eq_of_L2, fcSmooth_γ_fst, fcSmooth_γ_snd]
  have u1 : ‖(Realify.up (traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f) :
      CircleTraceSpace)‖ = ‖traceSmooth (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm f‖ := rfl
  have u2 : ‖(Realify.up (traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f) :
      CircleTraceSpace)‖ = ‖traceSmooth (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm f‖ := rfl
  rw [u1, u2]
  unfold fcRestrConst
  rw [hg] at e1 e2 ⊢
  nlinarith

theorem norm_fcRestrSmooth_le (f) :
    ‖fcRestrSmooth C Pt h₁ h₁₂ h₂ f‖ ≤
      Real.sqrt (fcRestrConst C Pt h₁ h₁₂ h₂) * ‖gReal Pt f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (fcRestrSmooth C Pt h₁ h₁₂ h₂ f)),
    ← Real.sqrt_sq (norm_nonneg (gReal Pt f)), ← Real.sqrt_mul (fcRestrConst_nonneg C Pt h₁ h₁₂ h₂)]
  exact Real.sqrt_le_sqrt (norm_sq_fcRestrSmooth_le C Pt h₁ h₁₂ h₂ f)

/-- **The annulus restriction on the completed graph.** -/
def fcRestr :
    Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ]
      Va (1 / 2) (Real.log (ρ₂ / ρ₁)) :=
  (fcRestrSmooth C Pt h₁ h₁₂ h₂).extendOfNorm (gReal Pt)

theorem fcRestr_graph (f) :
    fcRestr C Pt h₁ h₁₂ h₂ (gReal Pt f) = ΦVa _ _ (fcSmooth C Pt h₁ h₁₂ h₂ f) :=
  LinearMap.extendOfNorm_eq (gReal_denseRange Pt) ⟨_, norm_fcRestrSmooth_le C Pt h₁ h₁₂ h₂⟩ f

theorem fcRestr_graph_q_eq (f) :
    qVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (fcRestr C Pt h₁ h₁₂ h₂ (gReal Pt f))
        (fcRestr C Pt h₁ h₁₂ h₂ (gReal Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [fcRestr_graph]; exact fcSmooth_q_eq C Pt h₁ h₁₂ h₂ f

theorem fcRestr_graph_m_eq (f) :
    mVa (1 / 2) (Real.log (ρ₂ / ρ₁)) (fcRestr C Pt h₁ h₁₂ h₂ (gReal Pt f))
        (fcRestr C Pt h₁ h₁₂ h₂ (gReal Pt f)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) C.j) z := by
  rw [fcRestr_graph]; exact fcSmooth_m_eq C Pt h₁ h₁₂ h₂ f

/-- **The trace of the annulus restriction at `s = 0`** is the circle trace at `ρ₁`. -/
theorem fcRestr_γ_fst (u) :
    (γVa _ _ (fcRestr C Pt h₁ h₁₂ h₂ u)).fst =
      neckTraceReal (C.circle ρ₁ h₁ (h₁₂.trans h₂)) Pt Ar Hm u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq ((ContinuousLinearMap.fst ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((γVa _ _).continuous.comp (fcRestr C Pt h₁ h₁₂ h₂).continuous)))
      (neckTraceReal _ Pt Ar Hm).continuous) fun f => ?_
  rw [fcRestr_graph, γVa_ΦVa, fcSmooth_γ_fst, gReal_apply, neckTraceReal_ofSmooth]

/-- **The trace of the annulus restriction at `s = L`** is the circle trace at `ρ₂`. -/
theorem fcRestr_γ_snd (u) :
    (γVa _ _ (fcRestr C Pt h₁ h₁₂ h₂ u)).snd =
      neckTraceReal (C.circle ρ₂ (h₁.trans h₁₂) h₂) Pt Ar Hm u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq ((ContinuousLinearMap.snd ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).continuous.comp
      ((γVa _ _).continuous.comp (fcRestr C Pt h₁ h₁₂ h₂).continuous)))
      (neckTraceReal _ Pt Ar Hm).continuous) fun f => ?_
  rw [fcRestr_graph, γVa_ΦVa, fcSmooth_γ_snd, gReal_apply, neckTraceReal_ofSmooth]

variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

/-- **Annulus energy ≤ total energy** on the completed graph (any AtlasPort closed form). -/
theorem fcRestr_q_le (u) :
    qVa _ _ (fcRestr C Pt h₁ h₁₂ h₂ u) (fcRestr C Pt h₁ h₁₂ h₂ u) ≤
      (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q u u := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (qVa _ _)).comp (fcRestr C Pt h₁ h₁₂ h₂).continuous)
      (continuous_diag_clm (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).q)) fun f => ?_
  rw [fcRestr_graph]
  refine (fcSmooth_q_le C Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ f).symm

/-- **Annulus mass ≤ total mass** on the completed graph. -/
theorem fcRestr_m_le (u) :
    mVa _ _ (fcRestr C Pt h₁ h₁₂ h₂ u) (fcRestr C Pt h₁ h₁₂ h₂ u) ≤
      ‖(atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι u‖ ^ 2 := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_le ((continuous_diag_clm (mVa _ _)).comp (fcRestr C Pt h₁ h₁₂ h₂).continuous)
      ((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).ι.continuous.norm.pow 2)) fun f => ?_
  rw [fcRestr_graph]
  refine (fcSmooth_m_le C Pt h₁ h₁₂ h₂ f).trans (le_of_eq ?_)
  exact (atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ f).symm

end Map

end ArithCoh.Jorgenson.Gluing.CappedHS
