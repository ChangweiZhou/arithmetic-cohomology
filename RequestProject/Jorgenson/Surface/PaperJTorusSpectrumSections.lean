module

public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrumAbstract
public import RequestProject.Jorgenson.Surface.PaperJTorus
public import RequestProject.Jorgenson.ForwardFlatTorusAreaCoordinates
public import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
public import RequestProject.Jorgenson.ForwardFlatTorusFourierDerivatives
public import RequestProject.Jorgenson.ForwardFlatTorusFourierBasis

/-!
# Smooth sections of the flat-torus lines as twisted periodic functions

For a line atlas `𝔛` on the flat torus whose charts are `torusChart a b hb` and whose cocycle is
the character `charExp ε δ` of the lattice (the scalar line: `ε = δ = false`; the flat spin lines
`torusSpin a b hb ε δ`):

* `secU f : FlatTorus → ℂ` (continuous) and `secV f : ℝ² → ℂ` (smooth, `charExp`-twisted
  periodic, `secV f q = charExp q * secU f (mk q)`) are the global functions of a smooth section
  `f`; on every chart target `coef f j z = secV f (C⁻¹ z)` and
  `dbarcoef f j z = dbarOf (secV f) (C⁻¹ z)`.
* `chart_integral_sum`: `∑ᵢ ∫ χᵢ(z) Ψ(φᵢ⁻¹ z) dz = b ∫_{(ℝ/ℤ)²} Ψ` for continuous `Ψ` on the
  torus (any partition of unity subordinate to the charts).
* `pairing_eq`, `formPairing_eq`: the AtlasPort `L²` pairings of smooth sections and of their
  `∂̄`s are `b ∫_{(ℝ/ℤ)²} conj(·)·(·)` of the descended functions.
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory
open scoped ContDiff Manifold Real InnerProductSpace ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.ForwardFlatTorus

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum

local instance torusSpectrumCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusSpectrumCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Basic torus facts -/

/-- The projection `ℝ² → (ℝ/ℤ)²`. -/
def mk (q : ℝ × ℝ) : FlatTorus := ((q.1 : UnitAddCircle), (q.2 : UnitAddCircle))

theorem continuous_mk : Continuous mk :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

theorem mk_add_int (q : ℝ × ℝ) (m n : ℤ) : mk (q + ((m : ℝ), (n : ℝ))) = mk q := by
  simp only [mk, Prod.fst_add, Prod.snd_add, AddCircle.coe_add]
  congr 1
  · rw [show (((m : ℝ)) : UnitAddCircle) = 0 by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩, add_zero]
  · rw [show (((n : ℝ)) : UnitAddCircle) = 0 by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩, add_zero]

/-- The fundamental box of the chart `k`. -/
def box (k : Bool × Bool) : Set (ℝ × ℝ) :=
  Ioo (offset k.1) (offset k.1 + 1) ×ˢ Ioo (offset k.2) (offset k.2 + 1)

theorem isOpen_box (k : Bool × Bool) : IsOpen (box k) := isOpen_Ioo.prod isOpen_Ioo

theorem coe_circleChart_any (c : ℝ) (p : UnitAddCircle) : ((circleChart c p : ℝ) : UnitAddCircle) = p :=
  (AddCircle.equivIco 1 c).symm_apply_apply p

theorem mk_lift (k : Bool × Bool) (p : FlatTorus) : mk (lift k p) = p := by
  simp only [mk, lift, coe_circleChart_any]

theorem lift_mk_eq_add (k : Bool × Bool) (q : ℝ × ℝ) :
    ∃ m n : ℤ, lift k (mk q) = q + ((m : ℝ), (n : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_int_of_coe_eq (u := q.1) (v := circleChart (offset k.1) (q.1 : UnitAddCircle))
    (coe_circleChart_any _ _).symm
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq (u := q.2) (v := circleChart (offset k.2) (q.2 : UnitAddCircle))
    (coe_circleChart_any _ _).symm
  exact ⟨m, n, Prod.ext (by simp [lift, mk]; linarith) (by simp [lift, mk]; linarith)⟩

theorem circleChart_coe_of_mem {c x : ℝ} (hx : x ∈ Ioo c (c + 1)) :
    circleChart c (x : UnitAddCircle) = x :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) c).left_inv hx

theorem lift_mk_of_mem_box {k : Bool × Bool} {q : ℝ × ℝ} (hq : q ∈ box k) : lift k (mk q) = q :=
  Prod.ext (circleChart_coe_of_mem hq.1) (circleChart_coe_of_mem hq.2)

variable (a b : ℝ) (hb : 0 < b)

theorem torusChart_symm_eq (k : Bool × Bool) (z : ℂ) :
    (torusChart a b hb k).symm z = mk ((coordHomeo a b hb).symm z) := rfl

theorem torusChart_eq (k : Bool × Bool) (p : FlatTorus) :
    torusChart a b hb k p = coordHomeo a b hb (lift k p) := rfl

theorem mem_torusChart_target {k : Bool × Bool} {z : ℂ} :
    z ∈ (torusChart a b hb k).target ↔ (coordHomeo a b hb).symm z ∈ box k := by
  simp [torusChart, box, circleChart, OpenPartialHomeomorph.prod_target]

theorem mk_mem_source_of_mem_box {k : Bool × Bool} {q : ℝ × ℝ} (hq : q ∈ box k) :
    mk q ∈ (torusChart a b hb k).source := by
  have h : coordHomeo a b hb q ∈ (torusChart a b hb k).target := by
    rw [mem_torusChart_target, Homeomorph.symm_apply_apply]; exact hq
  have := (torusChart a b hb k).map_target h
  rwa [torusChart_symm_eq, Homeomorph.symm_apply_apply] at this

theorem lift_mem_box {k : Bool × Bool} {p : FlatTorus} (hp : p ∈ (torusChart a b hb k).source) :
    lift k p ∈ box k := by
  have h := (torusChart a b hb k).map_source hp
  rw [mem_torusChart_target, torusChart_eq, Homeomorph.symm_apply_apply] at h
  exact h

theorem coordHomeo_symm_apply (z : ℂ) :
    (coordHomeo a b hb).symm z = (z.re - a * z.im / b, z.im / b) := rfl

/-! ### The character -/

variable (ε δ : Bool)

theorem charExp_zero : charExp ε δ 0 = 1 := by simp [charExp]

theorem charExp_neg_mul (q : ℝ × ℝ) : charExp ε δ (-q) * charExp ε δ q = 1 := by
  rw [charExp_mul, neg_add_cancel, charExp_zero]

theorem star_charExp (q : ℝ × ℝ) : star (charExp ε δ q) = charExp ε δ (-q) := by
  rw [charExp, charExp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem star_charExp_mul_self (q : ℝ × ℝ) : star (charExp ε δ q) * charExp ε δ q = 1 := by
  rw [star_charExp, charExp_neg_mul]

theorem continuous_charExp : Continuous (charExp ε δ) := by
  unfold charExp
  fun_prop

/-- `Φ(q + (m, n)) = (−1)^{εm+δn} Φ(q)`. -/
def TwPer (Φ : ℝ × ℝ → ℂ) : Prop :=
  ∀ (q : ℝ × ℝ) (m n : ℤ), Φ (q + ((m : ℝ), (n : ℝ))) = charExp ε δ ((m : ℝ), (n : ℝ)) * Φ q

/-- The descended function `p ↦ charExp(−q) Φ(q)` for any lift `q` of `p`. -/
def desc (Φ : ℝ × ℝ → ℂ) (p : FlatTorus) : ℂ :=
  charExp ε δ (-lift (false, false) p) * Φ (lift (false, false) p)

variable {ε δ}

theorem desc_mk {Φ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (q : ℝ × ℝ) :
    desc ε δ Φ (mk q) = charExp ε δ (-q) * Φ q := by
  obtain ⟨m, n, h⟩ := lift_mk_eq_add (false, false) q
  rw [desc, h, hΦ, ← mul_assoc, charExp_mul]
  congr 2
  abel

theorem desc_lift {Φ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (k : Bool × Bool) (p : FlatTorus) :
    desc ε δ Φ p = charExp ε δ (-lift k p) * Φ (lift k p) := by
  conv_lhs => rw [← mk_lift k p]
  exact desc_mk hΦ _

theorem exists_source (p : FlatTorus) : ∃ k : Bool × Bool, p ∈ (torusChart a b hb k).source := by
  obtain ⟨k1, h1⟩ := exists_offset p.1
  obtain ⟨k2, h2⟩ := exists_offset p.2
  exact ⟨(k1, k2), (mem_torusChart_source a b hb).mpr ⟨h1, h2⟩⟩

theorem desc_continuous {Φ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (hc : Continuous Φ) :
    Continuous (desc ε δ Φ) := by
  have hb : (0 : ℝ) < 1 := one_pos
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨k, hk⟩ := exists_source 0 1 hb p
  have hl := (lift_continuousOn 0 1 hb k).continuousAt
    ((torusChart 0 1 hb k).open_source.mem_nhds hk)
  have h2 : ContinuousAt (fun p => charExp ε δ (-lift k p) * Φ (lift k p)) p :=
    ((continuous_charExp ε δ).continuousAt.comp hl.neg).mul (hc.continuousAt.comp hl)
  exact h2.congr (Eventually.of_forall fun p' => (desc_lift hΦ k p').symm)

theorem TwPer.add {Φ Ψ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (hΨ : TwPer ε δ Ψ) :
    TwPer ε δ (Φ + Ψ) := by
  intro q m n
  simp only [Pi.add_apply, hΦ q m n, hΨ q m n, mul_add]

theorem TwPer.const_mul {Φ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (c : ℂ) :
    TwPer ε δ (fun q => c * Φ q) := by
  intro q m n
  simp only [hΦ q m n]
  ring

/-! ### Integration over the charts -/

/-- `(ℝ/ℤ)^{Fin 2} → (ℝ/ℤ)²`. -/
def tt (x : UnitAddTorus (Fin 2)) : FlatTorus := (x 0, x 1)

theorem continuous_tt : Continuous tt :=
  (continuous_apply 0).prodMk (continuous_apply 1)

/-- The offsets of the chart `k`. -/
def offs (k : Bool × Bool) : Fin 2 → ℝ := ![offset k.1, offset k.2]

/-- The half-open cell of the chart `k`. -/
def cell (k : Bool × Bool) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun i => Ioc (offs k i) (offs k i + 1))

theorem measurePreserving_cell (k : Bool × Bool) :
    MeasurePreserving flatUnitProjection ((volume : Measure (Fin 2 → ℝ)).restrict (cell k))
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hc : ∀ i : Fin 2, MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Ioc (offs k i) (offs k i + 1))) AddCircle.haarAddCircle := by
    intro i
    simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
      UnitAddCircle.measurePreserving_mk (offs k i)
  have h := measurePreserving_pi
    (fun i : Fin 2 => (volume : Measure ℝ).restrict (Ioc (offs k i) (offs k i + 1)))
    (fun _ : Fin 2 => AddCircle.haarAddCircle) hc
  change MeasurePreserving flatUnitProjection
    ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict (cell k))
    (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle))
  rw [cell, Measure.restrict_pi_pi]
  exact h

theorem integral_cell (k : Bool × Bool) (H : UnitAddTorus (Fin 2) → ℂ) (hH : Continuous H) :
    ∫ x, (cell k).indicator (fun x => H (flatUnitProjection x)) x = ∫ x, H x := by
  have hmeas : MeasurableSet (cell k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [integral_indicator hmeas, ← (measurePreserving_cell k).map_eq]
  exact (integral_map (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_apply i)).aemeasurable hH.aestronglyMeasurable).symm

theorem offs_zero (k : Bool × Bool) : offs k 0 = offset k.1 := rfl
theorem offs_one (k : Bool × Bool) : offs k 1 = offset k.2 := rfl

theorem not_mem_source_of_right_end {k : Bool × Bool} {p : FlatTorus}
    (h : p.1 = ((offset k.1 : ℝ) : UnitAddCircle) ∨ p.2 = ((offset k.2 : ℝ) : UnitAddCircle)) :
    p ∉ (torusChart a b hb k).source := by
  rw [mem_torusChart_source, circleChart_source, circleChart_source]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h1 h
  · exact h2 h

theorem coe_add_one (c : ℝ) : (((c + 1 : ℝ)) : UnitAddCircle) = ((c : ℝ) : UnitAddCircle) := by
  rw [AddCircle.coe_add]
  rw [show (((1 : ℝ)) : UnitAddCircle) = 0 by rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩,
    add_zero]

open Classical in
/-- One chart: `∫ 𝟙_target(z) w(φ⁻¹z) Ψ(φ⁻¹z) dz = b ∫_{(ℝ/ℤ)²} wΨ` for `w` vanishing off the
chart source. -/
theorem chart_integral (k : Bool × Bool) (w : FlatTorus → ℝ)
    (hw : ∀ p, p ∉ (torusChart a b hb k).source → w p = 0)
    (Ψ : FlatTorus → ℂ) (hc : Continuous fun p => (w p : ℂ) * Ψ p) :
    ∫ z, (if z ∈ (torusChart a b hb k).target then (w ((torusChart a b hb k).symm z) : ℂ) else 0) *
        Ψ ((torusChart a b hb k).symm z) =
      b * ∫ x : UnitAddTorus (Fin 2), (w (tt x) : ℂ) * Ψ (tt x) := by
  classical
  set g : ℂ → ℂ := fun z =>
    (if z ∈ (torusChart a b hb k).target then (w ((torusChart a b hb k).symm z) : ℂ) else 0) *
        Ψ ((torusChart a b hb k).symm z)
  let e := flatPeriodCoordinatePiHomeomorph a b hb.ne'
  have hmap : Measure.map e.toMeasurableEquiv (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |b⁻¹| • (volume : Measure ℂ) :=
    flatPeriodCoordinatePi_map_volume a b hb.ne'
  have h1 : ∫ x, g (e x) = |b⁻¹| * ∫ z, g z := by
    have h := integral_map_equiv (μ := (volume : Measure (Fin 2 → ℝ))) e.toMeasurableEquiv g
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul] at h
    exact h.symm
  have hsymm : ∀ x : Fin 2 → ℝ, (coordHomeo a b hb).symm (e x) = (x 0, x 1) := by
    intro x
    exact (coordHomeo a b hb).symm_apply_apply (x 0, x 1)
  have h2 : ∀ x, g (e x) = (cell k).indicator
      (fun x => (w (tt (flatUnitProjection x)) : ℂ) * Ψ (tt (flatUnitProjection x))) x := by
    intro x
    simp only [g, torusChart_symm_eq, hsymm, mem_torusChart_target]
    have hmk : mk (x 0, x 1) = tt (flatUnitProjection x) := rfl
    rw [hmk]
    by_cases hbox : (x 0, x 1) ∈ box k
    · rw [if_pos hbox, Set.indicator_of_mem]
      intro i _
      fin_cases i
      · exact ⟨hbox.1.1, hbox.1.2.le⟩
      · exact ⟨hbox.2.1, hbox.2.2.le⟩
    · rw [if_neg hbox, zero_mul]
      by_cases hcell : x ∈ cell k
      · rw [Set.indicator_of_mem hcell]
        have h0 : x 0 ∈ Ioc (offset k.1) (offset k.1 + 1) := hcell 0 (mem_univ _)
        have h1' : x 1 ∈ Ioc (offset k.2) (offset k.2 + 1) := hcell 1 (mem_univ _)
        have hend : x 0 = offset k.1 + 1 ∨ x 1 = offset k.2 + 1 := by
          by_contra hne
          push_neg at hne
          exact hbox ⟨⟨h0.1, lt_of_le_of_ne h0.2 hne.1⟩, ⟨h1'.1, lt_of_le_of_ne h1'.2 hne.2⟩⟩
        have hns : tt (flatUnitProjection x) ∉ (torusChart a b hb k).source := by
          apply not_mem_source_of_right_end
          rcases hend with h | h
          · left
            change ((x 0 : ℝ) : UnitAddCircle) = _
            rw [h, coe_add_one]
          · right
            change ((x 1 : ℝ) : UnitAddCircle) = _
            rw [h, coe_add_one]
        rw [hw _ hns]
        simp
      · rw [Set.indicator_of_notMem hcell]
  have h3 : ∫ x, g (e x) = ∫ x : UnitAddTorus (Fin 2), (w (tt x) : ℂ) * Ψ (tt x) := by
    simp_rw [h2]
    exact integral_cell k (fun x => (w (tt x) : ℂ) * Ψ (tt x)) (hc.comp continuous_tt)
  have hbinv : |b⁻¹| = b⁻¹ := abs_of_pos (inv_pos.mpr hb)
  rw [hbinv] at h1
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have : ∫ z, g z = (b : ℂ) * ∫ x, g (e x) := by
    rw [h1]; push_cast; field_simp
  change ∫ z, g z = _
  rw [this, h3]

/-! ### Line atlases on the flat torus with a character cocycle -/

section Atlas

variable (𝔛 : LineAtlas FlatTorus)

theorem weight_continuous (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    Continuous (P.weight i) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (𝔛.chart i.val).source
  · have hs : ContinuousOn (fun z => P.weight i ((𝔛.chart i.val).symm z)) (𝔛.chart i.val).target :=
      (P.smooth i i.val).continuousOn
    have hc := (hs.continuousAt ((𝔛.chart i.val).open_target.mem_nhds
      ((𝔛.chart i.val).map_source hp))).comp ((𝔛.chart i.val).continuousAt hp)
    apply hc.congr
    filter_upwards [(𝔛.chart i.val).open_source.mem_nhds hp] with q hq
    simp only [Function.comp_apply, (𝔛.chart i.val).left_inv hq]
  · have : p ∉ tsupport (P.weight i) := fun h => hp (P.support i h)
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp this).symm

variable (idx : 𝔛.ι → Bool × Bool) (hchart : ∀ i, 𝔛.chart i = torusChart a b hb (idx i))

include hchart in
/-- **Integration over the charts**: `∑ᵢ ∫ χᵢ(z) Ψ(φᵢ⁻¹ z) dz = b ∫_{(ℝ/ℤ)²} Ψ`. -/
theorem chart_integral_sum (P : ComplexFibreFiniteFramePartition 𝔛) (Ψ : FlatTorus → ℂ)
    (hΨ : Continuous Ψ) :
    ∑ i : P.frames, ∫ z, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * Ψ ((𝔛.chart i.val).symm z) =
      b * ∫ x : UnitAddTorus (Fin 2), Ψ (tt x) := by
  classical
  have hterm : ∀ i : P.frames,
      ∫ z, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * Ψ ((𝔛.chart i.val).symm z) =
        b * ∫ x, (P.weight i (tt x) : ℂ) * Ψ (tt x) := by
    intro i
    have hw : ∀ p, p ∉ (torusChart a b hb (idx i.val)).source → P.weight i p = 0 := by
      intro p hp
      apply image_eq_zero_of_notMem_tsupport
      intro h'
      apply hp
      rw [← hchart]
      exact P.support i h'
    have h := chart_integral a b hb (idx i.val) (P.weight i) hw Ψ
      ((Complex.continuous_ofReal.comp (weight_continuous 𝔛 P i)).mul hΨ)
    rw [← h]
    congr 1
    funext z
    unfold complexFibrePartitionChartWeight complexFibreLineFrameChart
    rw [hchart]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← integral_finset_sum]
  · congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one, one_mul]
  · intro i _
    exact (((Complex.continuous_ofReal.comp (weight_continuous 𝔛 P i)).comp continuous_tt).mul
      (hΨ.comp continuous_tt)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (ε δ)
  (hcoeff : ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
    𝔛.coeff i j z = charExp ε δ (lift (idx i) ((𝔛.chart i).symm z) - lift (idx j) ((𝔛.chart i).symm z)))

/-- The descended torus function of a smooth section. -/
def secU (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (p : FlatTorus) : ℂ :=
  charExp ε δ (-lift (idx (𝔛.cover p).choose) p) *
    complexFibreOriginalLineCoefficient 𝔛 f (𝔛.cover p).choose (𝔛.chart (𝔛.cover p).choose p)

include hcoeff in
theorem secU_eq (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {j : 𝔛.ι} {p : FlatTorus}
    (hp : p ∈ (𝔛.chart j).source) :
    secU ε δ 𝔛 idx f p = charExp ε δ (-lift (idx j) p) *
      complexFibreOriginalLineCoefficient 𝔛 f j (𝔛.chart j p) := by
  set i := (𝔛.cover p).choose
  have hi : p ∈ (𝔛.chart i).source := (𝔛.cover p).choose_spec
  have hz : 𝔛.chart i p ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source := by
    refine ⟨(𝔛.chart i).map_source hi, ?_⟩
    change (𝔛.chart i).symm (𝔛.chart i p) ∈ (𝔛.chart j).source
    rw [(𝔛.chart i).left_inv hi]
    exact hp
  have ht := complexFibreOriginalLineCoefficient_transition 𝔛 f i j hz
  unfold complexFibreLineFrameCoefficient at ht
  have hT : ((𝔛.chart i).symm.trans (𝔛.chart j)) (𝔛.chart i p) = 𝔛.chart j p := by
    change 𝔛.chart j ((𝔛.chart i).symm (𝔛.chart i p)) = _
    rw [(𝔛.chart i).left_inv hi]
  change complexFibreOriginalLineCoefficient 𝔛 f i (𝔛.chart i p) =
    𝔛.coeff i j (𝔛.chart i p) * complexFibreOriginalLineCoefficient 𝔛 f j
      (((𝔛.chart i).symm.trans (𝔛.chart j)) (𝔛.chart i p)) at ht
  rw [hT, hcoeff i j _ hz, (𝔛.chart i).left_inv hi] at ht
  change charExp ε δ (-lift (idx i) p) * complexFibreOriginalLineCoefficient 𝔛 f i (𝔛.chart i p) = _
  rw [ht, ← mul_assoc, charExp_mul]
  congr 2
  abel

include hchart hcoeff in
theorem secU_continuous (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    Continuous (secU ε δ 𝔛 idx f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨j, hj⟩ := 𝔛.cover p
  have hsrc : (𝔛.chart j).source = (torusChart a b hb (idx j)).source := by rw [hchart]
  have hl : ContinuousAt (lift (idx j)) p :=
    (lift_continuousOn a b hb (idx j)).continuousAt
      ((torusChart a b hb (idx j)).open_source.mem_nhds (hsrc ▸ hj))
  have hcoef : ContinuousAt (fun q => complexFibreOriginalLineCoefficient 𝔛 f j (𝔛.chart j q)) p :=
    ((complexFibreOriginalLineCoefficient_continuousOn 𝔛 f j).continuousAt
      ((𝔛.chart j).open_target.mem_nhds ((𝔛.chart j).map_source hj))).comp
      ((𝔛.chart j).continuousAt hj)
  have h2 := ((continuous_charExp ε δ).continuousAt.comp hl.neg).mul hcoef
  apply h2.congr
  filter_upwards [(𝔛.chart j).open_source.mem_nhds hj] with q hq
  exact (secU_eq ε δ 𝔛 idx hcoeff f hq).symm

/-- The twisted periodic function on `ℝ²` of a smooth section. -/
def secV (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (q : ℝ × ℝ) : ℂ :=
  charExp ε δ q * secU ε δ 𝔛 idx f (mk q)

theorem secV_twPer (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    TwPer ε δ (secV ε δ 𝔛 idx f) := by
  intro q m n
  simp only [secV, mk_add_int, ← charExp_mul]
  ring

theorem desc_secV (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    desc ε δ (secV ε δ 𝔛 idx f) = secU ε δ 𝔛 idx f := by
  funext p
  rw [← mk_lift (false, false) p, desc_mk (secV_twPer ε δ 𝔛 idx f), secV, ← mul_assoc,
    charExp_neg_mul, one_mul]

include hchart hcoeff in
/-- On every chart target the coefficient is `secV ∘ C⁻¹`. -/
theorem coef_eq_secV (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ (𝔛.chart j).target) :
    complexFibreOriginalLineCoefficient 𝔛 f j z = secV ε δ 𝔛 idx f ((coordHomeo a b hb).symm z) := by
  have hz' : z ∈ (torusChart a b hb (idx j)).target := by rw [← hchart]; exact hz
  have hq := (mem_torusChart_target a b hb).mp hz'
  have hp : mk ((coordHomeo a b hb).symm z) = (𝔛.chart j).symm z := by
    rw [hchart, torusChart_symm_eq]
  have hps : mk ((coordHomeo a b hb).symm z) ∈ (𝔛.chart j).source := by
    rw [hp]; exact (𝔛.chart j).map_target hz
  rw [secV, secU_eq ε δ 𝔛 idx hcoeff f hps, lift_mk_of_mem_box hq, ← mul_assoc,
    mul_comm (charExp ε δ _), charExp_neg_mul, one_mul, hp, (𝔛.chart j).right_inv hz]

include hchart hcoeff in
theorem secV_contDiff (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    ContDiff ℝ ∞ (secV ε δ 𝔛 idx f) := by
  rw [contDiff_iff_contDiffAt]
  intro q0
  obtain ⟨j, hj⟩ := 𝔛.cover (mk q0)
  have hj' : mk q0 ∈ (torusChart a b hb (idx j)).source := by rw [← hchart]; exact hj
  obtain ⟨m, n, hmn⟩ := lift_mk_eq_add (idx j) q0
  have hbox := lift_mem_box a b hb hj'
  rw [hmn] at hbox
  set t : ℝ × ℝ := ((m : ℝ), (n : ℝ))
  have hev : ∀ᶠ q in 𝓝 q0, q + t ∈ box (idx j) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_box _).mem_nhds hbox)
  have hloc : ∀ᶠ q in 𝓝 q0, secV ε δ 𝔛 idx f q =
      charExp ε δ (-t) * complexFibreOriginalLineCoefficient 𝔛 f j (coordHomeo a b hb (q + t)) := by
    filter_upwards [hev] with q hq
    have hz : coordHomeo a b hb (q + t) ∈ (𝔛.chart j).target := by
      rw [hchart, mem_torusChart_target, Homeomorph.symm_apply_apply]; exact hq
    rw [coef_eq_secV a b hb ε δ 𝔛 idx hchart hcoeff f hz, Homeomorph.symm_apply_apply,
      secV_twPer ε δ 𝔛 idx f q m n, ← mul_assoc, charExp_neg_mul, one_mul]
  have htz : coordHomeo a b hb (q0 + t) ∈ (𝔛.chart j).target := by
    rw [hchart, mem_torusChart_target, Homeomorph.symm_apply_apply]; exact hbox
  have hcd : ContDiffAt ℝ ∞ (complexFibreOriginalLineCoefficient 𝔛 f j)
      (coordHomeo a b hb (q0 + t)) :=
    (complexFibreOriginalLineCoefficient_contDiffOn 𝔛 f j).contDiffAt
      ((𝔛.chart j).open_target.mem_nhds htz)
  have hC : ContDiff ℝ ∞ (fun q : ℝ × ℝ => coordHomeo a b hb (q + t)) :=
    (flatPeriodCoordinateEquiv a b hb.ne').contDiff.comp (contDiff_id.add contDiff_const)
  have hfin : ContDiffAt ℝ ∞ (fun q => charExp ε δ (-t) *
      complexFibreOriginalLineCoefficient 𝔛 f j (coordHomeo a b hb (q + t))) q0 :=
    contDiffAt_const.mul (hcd.comp (f := fun q : ℝ × ℝ => coordHomeo a b hb (q + t)) q0
      hC.contDiffAt)
  exact hfin.congr_of_eventuallyEq hloc

/-- The `∂̄`-coefficient of the chart function `V ∘ C⁻¹`, at the point `C q`. -/
def dbarOf (V : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  localDbar (fun w => V ((coordHomeo a b hb).symm w)) (coordHomeo a b hb q)

include hchart hcoeff in
theorem dbarCoef_eq (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ (𝔛.chart j).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f j z =
      dbarOf a b hb (secV ε δ 𝔛 idx f) ((coordHomeo a b hb).symm z) := by
  rw [complexFibreOriginalLineDbarCoefficient_eq_localDbar 𝔛 f j hz, dbarOf,
    Homeomorph.apply_symm_apply]
  have he : complexFibreOriginalLineCoefficient 𝔛 f j =ᶠ[𝓝 z]
      fun w => secV ε δ 𝔛 idx f ((coordHomeo a b hb).symm w) := by
    filter_upwards [(𝔛.chart j).open_target.mem_nhds hz] with w hw
    exact coef_eq_secV a b hb ε δ 𝔛 idx hchart hcoeff f hw
  unfold localDbar
  rw [he.fderiv_eq]

theorem coordHomeo_symm_add (w w' : ℂ) :
    (coordHomeo a b hb).symm (w + w') = (coordHomeo a b hb).symm w + (coordHomeo a b hb).symm w' :=
  map_add (flatPeriodCoordinateEquiv a b hb.ne').symm w w'

theorem contDiff_coordHomeo_symm : ContDiff ℝ ∞ (coordHomeo a b hb).symm :=
  (flatPeriodCoordinateEquiv a b hb.ne').symm.contDiff

theorem dbarOf_twPer {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : Differentiable ℝ V) :
    TwPer ε δ (dbarOf a b hb V) := by
  intro q m n
  set t : ℝ × ℝ := ((m : ℝ), (n : ℝ))
  set G : ℂ → ℂ := fun w => V ((coordHomeo a b hb).symm w)
  have hGd : Differentiable ℝ G :=
    hd.comp ((contDiff_coordHomeo_symm a b hb).differentiable (by simp))
  have hG : (fun w => G (w + coordHomeo a b hb t)) = fun w => charExp ε δ t * G w := by
    funext w
    simp only [G, coordHomeo_symm_add, Homeomorph.symm_apply_apply]
    exact hV _ m n
  simp only [dbarOf, coordHomeo_add, localDbar]
  change dbarCoefficient (fderiv ℝ G (coordHomeo a b hb q + coordHomeo a b hb t)) =
    charExp ε δ t * dbarCoefficient (fderiv ℝ G (coordHomeo a b hb q))
  rw [← fderiv_comp_add_right, hG, fderiv_const_mul (hGd _), map_smul, smul_eq_mul]

theorem dbarOf_continuous {V : ℝ × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) :
    Continuous (dbarOf a b hb V) := by
  have hG : ContDiff ℝ ∞ (fun w => V ((coordHomeo a b hb).symm w)) :=
    hV.comp (contDiff_coordHomeo_symm a b hb)
  exact (dbarCoefficient.continuous.comp (hG.continuous_fderiv (by simp))).comp
    (coordHomeo a b hb).continuous

theorem eq_charExp_mul_desc {Φ : ℝ × ℝ → ℂ} (hΦ : TwPer ε δ Φ) (q : ℝ × ℝ) :
    Φ q = charExp ε δ q * desc ε δ Φ (mk q) := by
  rw [desc_mk hΦ, ← mul_assoc, mul_comm (charExp ε δ q), charExp_neg_mul, one_mul]

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem chartWeight_eq_zero {i : P.frames} {z : ℂ} (hz : z ∉ (𝔛.chart i.val).target) :
    complexFibrePartitionChartWeight 𝔛 P i z = 0 := by
  classical
  unfold complexFibrePartitionChartWeight complexFibreLineFrameChart
  rw [if_neg hz]

include hchart hcoeff in
/-- The AtlasPort `L²` pairing of smooth sections is `b ∫_{(ℝ/ℤ)²} conj(U_f) U_g`. -/
theorem pairing_eq (hA : ∀ i z, A.weight i z = 1) (hH : ∀ i z, H.weight i z = 1)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H f g =
      b * ∫ x : UnitAddTorus (Fin 2), star (secU ε δ 𝔛 idx f (tt x)) * secU ε δ 𝔛 idx g (tt x) := by
  rw [← chart_integral_sum a b hb 𝔛 idx hchart P
    (fun p => star (secU ε δ 𝔛 idx f p) * secU ε δ 𝔛 idx g p)
    ((continuous_star.comp (secU_continuous a b hb ε δ 𝔛 idx hchart hcoeff f)).mul
      (secU_continuous a b hb ε δ 𝔛 idx hchart hcoeff g))]
  unfold complexFibreIntegratedLinePairing
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext z
  unfold complexFibreSupportedLinePairingDensity
  by_cases hz : z ∈ (𝔛.chart i.val).target
  · rw [coef_eq_secV a b hb ε δ 𝔛 idx hchart hcoeff f hz,
      coef_eq_secV a b hb ε δ 𝔛 idx hchart hcoeff g hz, hA, hH, Complex.real_smul]
    have hp : mk ((coordHomeo a b hb).symm z) = (𝔛.chart i.val).symm z := by
      rw [hchart, torusChart_symm_eq]
    simp only [secV, hp, star_mul', mul_one, Complex.ofReal_one]
    have h1 := star_charExp_mul_self ε δ ((coordHomeo a b hb).symm z)
    linear_combination (↑(complexFibrePartitionChartWeight 𝔛 P i z) *
      star (secU ε δ 𝔛 idx f ((𝔛.chart i.val).symm z)) *
      secU ε δ 𝔛 idx g ((𝔛.chart i.val).symm z)) * h1
  · rw [chartWeight_eq_zero 𝔛 P hz]
    simp

include hchart hcoeff in
/-- The AtlasPort degree-one pairing of `∂̄f, ∂̄g` is `b ∫_{(ℝ/ℤ)²} conj(D_f) D_g`. -/
theorem formPairing_eq (hH : ∀ i z, H.weight i z = 1)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (complexFibreOpenLineDbar 𝔛 ⊤ g) =
      b * ∫ x : UnitAddTorus (Fin 2),
        star (desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx f)) (tt x)) *
          desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx g)) (tt x) := by
  have hdf := secV_contDiff a b hb ε δ 𝔛 idx hchart hcoeff f
  have hdg := secV_contDiff a b hb ε δ 𝔛 idx hchart hcoeff g
  have htf := dbarOf_twPer a b hb ε δ (secV_twPer ε δ 𝔛 idx f) (hdf.differentiable (by simp))
  have htg := dbarOf_twPer a b hb ε δ (secV_twPer ε δ 𝔛 idx g) (hdg.differentiable (by simp))
  rw [← chart_integral_sum a b hb 𝔛 idx hchart P
    (fun p => star (desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx f)) p) *
      desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx g)) p)
    ((continuous_star.comp (desc_continuous htf (dbarOf_continuous a b hb hdf))).mul
      (desc_continuous htg (dbarOf_continuous a b hb hdg)))]
  unfold complexFibreIntegratedFormPairing
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext z
  unfold complexFibreSupportedFormPairingDensity
  rw [complexFibreOriginalFormCoefficient_dbar, complexFibreOriginalFormCoefficient_dbar]
  by_cases hz : z ∈ (𝔛.chart i.val).target
  · rw [dbarCoef_eq a b hb ε δ 𝔛 idx hchart hcoeff f hz,
      dbarCoef_eq a b hb ε δ 𝔛 idx hchart hcoeff g hz, hH,
      eq_charExp_mul_desc ε δ htf, eq_charExp_mul_desc ε δ htg]
    have hp : mk ((coordHomeo a b hb).symm z) = (𝔛.chart i.val).symm z := by
      rw [hchart, torusChart_symm_eq]
    simp only [hp, map_mul, Complex.ofReal_one, one_mul]
    have h1 := star_charExp_mul_self ε δ ((coordHomeo a b hb).symm z)
    simp only [← Complex.star_def] at *
    linear_combination (↑(complexFibrePartitionChartWeight 𝔛 P i z) *
      star (desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx f)) ((𝔛.chart i.val).symm z)) *
      desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx g)) ((𝔛.chart i.val).symm z)) * h1
  · rw [chartWeight_eq_zero 𝔛 P hz]
    simp

include hchart hcoeff in
theorem inner_emb (hA : ∀ i z, A.weight i z = 1) (hH : ∀ i z, H.weight i z = 1)
    (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H f, complexFibreLineL2Embedding 𝔛 P A H g⟫_ℂ =
      b * ∫ x : UnitAddTorus (Fin 2),
        star (secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H f) (tt x)) *
          secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H g) (tt x) := by
  rw [complexFibreLineL2Embedding_inner]
  exact pairing_eq a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH _ _

include hchart hcoeff in
theorem inner_smoothDbar (hH : ∀ i z, H.weight i z = 1)
    (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2SmoothDbar 𝔛 P H A f, complexFibreLineL2SmoothDbar 𝔛 P H A g⟫_ℂ =
      b * ∫ x : UnitAddTorus (Fin 2),
        star (desc ε δ (dbarOf a b hb
          (secV ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H f))) (tt x)) *
          desc ε δ (dbarOf a b hb
            (secV ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H g))) (tt x) := by
  change ⟪complexFibreSmoothFormToL2 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H f)),
    complexFibreSmoothFormToL2 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H g))⟫_ℂ = _
  rw [complexFibreSmoothFormToL2_inner]
  exact formPairing_eq a b hb ε δ 𝔛 idx hchart hcoeff P H hH _ _

end Atlas

end ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
