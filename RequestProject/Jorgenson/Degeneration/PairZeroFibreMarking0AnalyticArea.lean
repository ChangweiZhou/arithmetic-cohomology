module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0AnalyticPeriods
public import RequestProject.Jorgenson.Degeneration.PairZeroTorusArea
public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrumSections

/-!
# The area identity `⟨dζ, dζ⟩ = Im τ′` on the Tate fibre

* `tDZComb τ`: `dζ` as a holomorphic form on the combined atlas `tateSpinCombinedAtlas τ`
  (Codex's charts and the pulled-back torus charts; coefficient `1` in the torus charts);
* `puInl`, `puInr`: a partition of unity on one half of a sum index, extended by zero;
* `flatChart_integral_gen` (Lemma A for a general period `τ′ = a + ib`):
  `∫_{target_k} ψ(chart_k⁻¹ z) dz = b ∫_T ψ dμ`;
* **`tDZ_formInner`**: `formInner (tFib τ) P dζ dζ = tateB τ` for every chart partition `P`
  (compute on the combined atlas with a partition supported in the torus charts, then use
  partition independence `formInner_indep`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

/-! ### Partitions of unity on a sum index -/

section PU

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Finite ι] [Finite κ]

/-- Extend a partition of unity indexed by `ι` by zero to `ι ⊕ κ`. -/
def puInl (P : PartitionOfUnity ι X) : PartitionOfUnity (ι ⊕ κ) X where
  toFun := Sum.elim P.toFun fun _ => 0
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := by
    rintro (i | k) x
    · exact P.nonneg i x
    · exact le_rfl
  sum_eq_one' x _ := by
    haveI := Fintype.ofFinite ι
    haveI := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.zero_apply, Finset.sum_const_zero,
      add_zero]
    rw [← finsum_eq_sum_of_fintype]
    exact P.sum_eq_one (mem_univ x)
  sum_le_one' x := by
    haveI := Fintype.ofFinite ι
    haveI := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.zero_apply, Finset.sum_const_zero,
      add_zero]
    rw [← finsum_eq_sum_of_fintype]
    exact P.sum_le_one x

/-- Extend a partition of unity indexed by `κ` by zero to `ι ⊕ κ`. -/
def puInr (P : PartitionOfUnity κ X) : PartitionOfUnity (ι ⊕ κ) X where
  toFun := Sum.elim (fun _ => 0) P.toFun
  locallyFinite' := locallyFinite_of_finite _
  nonneg' := by
    rintro (i | k) x
    · exact le_rfl
    · exact P.nonneg k x
  sum_eq_one' x _ := by
    haveI := Fintype.ofFinite ι
    haveI := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.zero_apply, Finset.sum_const_zero,
      zero_add]
    rw [← finsum_eq_sum_of_fintype]
    exact P.sum_eq_one (mem_univ x)
  sum_le_one' x := by
    haveI := Fintype.ofFinite ι
    haveI := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.zero_apply, Finset.sum_const_zero,
      zero_add]
    rw [← finsum_eq_sum_of_fintype]
    exact P.sum_le_one x

theorem puInl_apply_inl (P : PartitionOfUnity ι X) (i : ι) (x : X) :
    (puInl (κ := κ) P) (Sum.inl i) x = P i x := rfl

theorem puInl_apply_inr (P : PartitionOfUnity ι X) (k : κ) (x : X) :
    (puInl (κ := κ) P) (Sum.inr k) x = 0 := rfl

theorem puInr_apply_inl (P : PartitionOfUnity κ X) (i : ι) (x : X) :
    (puInr (ι := ι) P) (Sum.inl i) x = 0 := rfl

theorem puInr_apply_inr (P : PartitionOfUnity κ X) (k : κ) (x : X) :
    (puInr (ι := ι) P) (Sum.inr k) x = P k x := rfl

theorem tsupport_zero_fun : tsupport (fun _ : X => (0 : ℝ)) = ∅ := by
  simp [tsupport]

theorem finsum_sum_type' {α β : Type*} [Finite α] [Finite β] (F : α ⊕ β → ℂ) :
    ∑ᶠ i, F i = ∑ᶠ a, F (Sum.inl a) + ∑ᶠ b, F (Sum.inr b) := by
  haveI := Fintype.ofFinite α
  haveI := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]

end PU

variable (τ : Parameter)

/-! ### `dζ` on the combined atlas -/

/-- The torus charts have transition derivative `1`. -/
theorem tateChart_transition_deriv' (k l : Bool × Bool) {w : ℂ}
    (hw : w ∈ (transition (tateChart τ) k l).source) :
    deriv (transition (tateChart τ) k l) w = 1 := by
  rw [tateChart_transition_coe]
  exact torusTransition_deriv _ _ _ k l ((mem_tateChart_transition_source τ k l w).mp hw)

open scoped Classical in
/-- The coefficients of `dζ` on the combined atlas. -/
def tDZCombFun : ((tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool)) → ℂ → ℂ :=
  Sum.elim (fun a => (tDZ τ).1 a) fun k w => if w ∈ (tateChart τ k).target then 1 else 0

theorem tDZCombFun_mem : tDZCombFun τ ∈ ArithCoh.Theta.holForms (tateSpinCombinedAtlas τ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | k)
    · exact (tDZ τ).2.1 a
    · exact (differentiableOn_const (1 : ℂ)).congr fun w hw => if_pos hw
  · rintro (a | k) z hz
    · exact (tDZ τ).2.2.1 a z hz
    · exact if_neg hz
  · rintro (a | k) (b | l) z hz
    · have h := (tDZ τ).2.2.2 a b z hz
      have e1 := ArithCoh.Theta.canonicalCocycle_coeff_of_mem (tFib τ) (i := a) (j := b) hz
      have e2 := ArithCoh.Theta.canonicalCocycle_coeff_of_mem (tateSpinCombinedAtlas τ)
        (i := Sum.inl a) (j := Sum.inl b) hz
      rw [e1] at h
      rw [e2]
      exact h
    · rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
      have hT : transition (tateSpinCombinedAtlas τ).chart (Sum.inl a) (Sum.inr l) z ∈
          (tateChart τ l).target := (tateChart τ l).map_source hz.2
      change (tDZ τ).1 a z = _ * (if _ ∈ (tateChart τ l).target then (1 : ℂ) else 0)
      rw [if_pos hT, mul_one, tDZ_apply τ hz.1]
      exact tDZCoeff_eq_deriv τ a l hz.1 hz.2
    · rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
      set z' := transition (tateCombChart τ) (Sum.inr k) (Sum.inl b) z
      have hz' : z' ∈ ((tFib τ).chart b).target := (tateD τ b).map_source hz.2
      have hsymm : ((tFib τ).chart b).symm z' = (tateChart τ k).symm z :=
        (tateD τ b).left_inv hz.2
      have hk : ((tFib τ).chart b).symm z' ∈ (tateChart τ k).source := by
        rw [hsymm]; exact (tateChart τ k).map_target hz.1
      have hz1 : z ∈ (tateChart τ k).target := hz.1
      change (if z ∈ (tateChart τ k).target then (1 : ℂ) else 0) = _ * (tDZ τ).1 b z'
      rw [if_pos hz1, tDZ_apply τ hz', tDZCoeff_eq_deriv τ b k hz' hk]
      have hi := transition_deriv_inverse (tateCombChart τ) (tateCombChart_holo τ) (Sum.inr k)
        (Sum.inl b) hz
      rw [← hi, mul_comm]
      rfl
    · rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
      have hT : transition (tateSpinCombinedAtlas τ).chart (Sum.inr k) (Sum.inr l) z ∈
          (tateChart τ l).target := (tateChart τ l).map_source hz.2
      have hz1 : z ∈ (tateChart τ k).target := hz.1
      change (if z ∈ (tateChart τ k).target then (1 : ℂ) else 0) =
        _ * (if _ ∈ (tateChart τ l).target then (1 : ℂ) else 0)
      rw [if_pos hz1, if_pos hT, mul_one]
      exact (tateChart_transition_deriv' τ k l hz).symm

/-- **`dζ` on the combined atlas.** -/
def tDZComb : ArithCoh.Theta.holForms (tateSpinCombinedAtlas τ) := ⟨tDZCombFun τ, tDZCombFun_mem τ⟩

/-! ### Partitions on the combined atlas -/

/-- A chart partition of `tFib τ`, extended by zero over the torus charts. -/
def combPartInl (P : ArithCoh.Theta.ChartPartition (tFib τ)) :
    ArithCoh.Theta.ChartPartition (tateSpinCombinedAtlas τ) where
  toPartitionOfUnity := by
    letI := tateP1Atlas.fintype
    exact puInl P.toPartitionOfUnity
  subordinate := by
    rintro (a | k)
    · exact P.subordinate a
    · change tsupport (fun _ => (0 : ℝ)) ⊆ _
      rw [tsupport_zero_fun]
      exact empty_subset _

theorem exists_torusPartition : ∃ χ : PartitionOfUnity (Bool × Bool) (Fiber tateBase τ),
    χ.IsSubordinate fun k => (tateChart τ k).source := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (X := Fiber tateBase τ) (s := univ)
    isClosed_univ (fun k => (tateChart τ k).source) (fun k => (tateChart τ k).open_source)
    (fun p _ => by
      obtain ⟨k, hk⟩ := tateChart_cover τ p
      exact mem_iUnion.2 ⟨k, hk⟩)
  exact ⟨f, hf⟩

/-- A torus-chart partition on the combined atlas. -/
def combPartInr (χ : PartitionOfUnity (Bool × Bool) (Fiber tateBase τ))
    (hχ : χ.IsSubordinate fun k => (tateChart τ k).source) :
    ArithCoh.Theta.ChartPartition (tateSpinCombinedAtlas τ) where
  toPartitionOfUnity := by
    letI := tateP1Atlas.fintype
    exact puInr χ
  subordinate := by
    rintro (a | k)
    · change tsupport (fun _ => (0 : ℝ)) ⊆ _
      rw [tsupport_zero_fun]
      exact empty_subset _
    · exact hχ k

/-! ### Lemma A for a general period -/

section LemmaA

variable (a b : ℝ) (hb : 0 < b)

theorem coordHomeo_map_volume_gen :
    Measure.map (coordHomeo a b hb) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal b⁻¹ • (volume : Measure ℂ) := by
  have h := ArithCoh.Jorgenson.ForwardFlatTorus.flatPeriodCoordinatePi_map_volume a b hb.ne'
  have he : ArithCoh.Jorgenson.ForwardFlatTorus.flatPeriodCoordinatePi a b =
      coordHomeo a b hb ∘ MeasurableEquiv.finTwoArrow := by
    funext x; rfl
  rw [he, ← Measure.map_map (coordHomeo a b hb).continuous.measurable
    MeasurableEquiv.finTwoArrow.measurable, (volume_preserving_finTwoArrow ℝ).map_eq] at h
  rw [h, abs_of_pos (inv_pos.mpr hb)]

theorem integral_coordHomeo_gen (G : ℂ → ℝ) :
    ∫ z, G z = b * ∫ x : ℝ × ℝ, G (coordHomeo a b hb x) := by
  rw [← (coordHomeo a b hb).measurableEmbedding.integral_map, coordHomeo_map_volume_gen a b hb,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hb).le, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hb.ne', one_mul]

/-- **Lemma A: integration in a flat chart**, general period. -/
theorem flatChart_integral_gen (k : Bool × Bool) {ψ : FlatTorus → ℝ} (hψ : Continuous ψ) :
    ∫ z in (torusChart a b hb k).target, ψ ((torusChart a b hb k).symm z) = b * ∫ p, ψ p := by
  rw [← integral_indicator (torusChart a b hb k).open_target.measurableSet,
    integral_coordHomeo_gen a b hb]
  congr 1
  set R := Ioo (offset k.1) (offset k.1 + 1) ×ˢ Ioo (offset k.2) (offset k.2 + 1)
  have hpt : ∀ x : ℝ × ℝ, (torusChart a b hb k).target.indicator
      (fun z => ψ ((torusChart a b hb k).symm z)) (coordHomeo a b hb x) =
      R.indicator (fun x => ψ (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) x)) x := by
    intro x
    have hmem : coordHomeo a b hb x ∈ (torusChart a b hb k).target ↔ x ∈ R := by
      rw [ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum.mem_torusChart_target,
        Homeomorph.symm_apply_apply]
      rfl
    by_cases hx : x ∈ R
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx,
        ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum.torusChart_symm_eq,
        Homeomorph.symm_apply_apply]
      rfl
    · rw [indicator_of_notMem (fun h => hx (hmem.mp h)), indicator_of_notMem hx]
  simp_rw [hpt]
  rw [integral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
    ← (measurePreserving_mk2 (offset k.1) (offset k.2)).map_eq,
    integral_map (measurePreserving_mk2 (offset k.1) (offset k.2)).measurable.aemeasurable
      hψ.aestronglyMeasurable]

end LemmaA

/-! ### The area identity -/

theorem formInner_combPartInl (P : ArithCoh.Theta.ChartPartition (tFib τ)) :
    ArithCoh.Theta.formInner _ (combPartInl τ P) (tDZComb τ) (tDZComb τ) =
      ArithCoh.Theta.formInner _ P (tDZ τ) (tDZ τ) := by
  letI := tateP1Atlas.fintype
  unfold ArithCoh.Theta.formInner
  refine (finsum_sum_type' (α := tateP1Atlas.ι ⊕ Unit) (β := Bool × Bool) _).trans ?_
  have h0 : ∀ k : Bool × Bool, ∫ z in ((tateSpinCombinedAtlas τ).chart (Sum.inr k)).target,
      (((combPartInl τ P).toPartitionOfUnity (Sum.inr k)
        (((tateSpinCombinedAtlas τ).chart (Sum.inr k)).symm z) : ℝ) : ℂ) *
        (tDZComb τ).1 (Sum.inr k) z * conj ((tDZComb τ).1 (Sum.inr k) z) = 0 := by
    intro k
    have : ∀ z, (((combPartInl τ P).toPartitionOfUnity (Sum.inr k)
        (((tateSpinCombinedAtlas τ).chart (Sum.inr k)).symm z) : ℝ) : ℂ) = 0 := fun z => by
      change (((0 : ℝ)) : ℂ) = 0
      simp
    simp [this]
  rw [finsum_eq_zero_of_forall_eq_zero h0, add_zero]
  rfl

theorem tDZComb_chartIntegral_inr (χ : PartitionOfUnity (Bool × Bool) (Fiber tateBase τ))
    (hχ : χ.IsSubordinate fun k => (tateChart τ k).source) (k : Bool × Bool) :
    ∫ z in ((tateSpinCombinedAtlas τ).chart (Sum.inr k)).target,
      (((combPartInr τ χ hχ).toPartitionOfUnity (Sum.inr k)
        (((tateSpinCombinedAtlas τ).chart (Sum.inr k)).symm z) : ℝ) : ℂ) *
        (tDZComb τ).1 (Sum.inr k) z * conj ((tDZComb τ).1 (Sum.inr k) z) =
      ((tateB τ * ∫ P, χ k ((tateHomeomorph τ).symm P) : ℝ) : ℂ) := by
  classical
  have hcongr : ∀ z ∈ ((tateSpinCombinedAtlas τ).chart (Sum.inr k)).target,
      (((combPartInr τ χ hχ).toPartitionOfUnity (Sum.inr k)
        (((tateSpinCombinedAtlas τ).chart (Sum.inr k)).symm z) : ℝ) : ℂ) *
        (tDZComb τ).1 (Sum.inr k) z * conj ((tDZComb τ).1 (Sum.inr k) z) =
      ((χ k ((tateHomeomorph τ).symm
        ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm z)) : ℝ) : ℂ) := by
    intro z hz
    have h1 : (tDZComb τ).1 (Sum.inr k) z = 1 := by
      change (if z ∈ (tateChart τ k).target then (1 : ℂ) else 0) = 1
      exact if_pos hz
    rw [h1, map_one, mul_one, mul_one]
    rfl
  rw [setIntegral_congr_fun ((tateSpinCombinedAtlas τ).chart (Sum.inr k)).open_target.measurableSet
    hcongr, integral_complex_ofReal]
  congr 1
  have ht : ((tateSpinCombinedAtlas τ).chart (Sum.inr k)).target =
      (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).target := by
    change (tateChart τ k).target = _
    simp [tateChart]
  rw [ht]
  exact flatChart_integral_gen (tateA τ) (tateB τ) (tateB_pos τ) k
    ((χ k).continuous.comp (tateHomeomorph τ).symm.continuous)

theorem formInner_combPartInr (χ : PartitionOfUnity (Bool × Bool) (Fiber tateBase τ))
    (hχ : χ.IsSubordinate fun k => (tateChart τ k).source) :
    ArithCoh.Theta.formInner _ (combPartInr τ χ hχ) (tDZComb τ) (tDZComb τ) = (tateB τ : ℂ) := by
  letI := tateP1Atlas.fintype
  unfold ArithCoh.Theta.formInner
  refine (finsum_sum_type' (α := tateP1Atlas.ι ⊕ Unit) (β := Bool × Bool) _).trans ?_
  have h0 : ∀ a : tateP1Atlas.ι ⊕ Unit, ∫ z in ((tateSpinCombinedAtlas τ).chart (Sum.inl a)).target,
      (((combPartInr τ χ hχ).toPartitionOfUnity (Sum.inl a)
        (((tateSpinCombinedAtlas τ).chart (Sum.inl a)).symm z) : ℝ) : ℂ) *
        (tDZComb τ).1 (Sum.inl a) z * conj ((tDZComb τ).1 (Sum.inl a) z) = 0 := by
    intro a
    have : ∀ z, (((combPartInr τ χ hχ).toPartitionOfUnity (Sum.inl a)
        (((tateSpinCombinedAtlas τ).chart (Sum.inl a)).symm z) : ℝ) : ℂ) = 0 := fun z => by
      change (((0 : ℝ)) : ℂ) = 0
      simp
    simp [this]
  rw [finsum_eq_zero_of_forall_eq_zero h0, zero_add, finsum_eq_sum_of_fintype]
  simp_rw [tDZComb_chartIntegral_inr τ χ hχ]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← integral_finset_sum]
  · have h1 : ∀ P : FlatTorus, ∑ k, χ k ((tateHomeomorph τ).symm P) = 1 := by
      intro P
      rw [← finsum_eq_sum_of_fintype]
      exact χ.sum_eq_one (mem_univ _)
    simp_rw [h1]
    simp [Measure.real, torus_volume_univ]
  · intro k _
    exact ((χ k).continuous.comp (tateHomeomorph τ).symm.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **The area identity on the Tate fibre: `⟨dζ, dζ⟩ = Im τ′`.** -/
theorem tDZ_formInner (P : ArithCoh.Theta.ChartPartition (tFib τ)) :
    ArithCoh.Theta.formInner _ P (tDZ τ) (tDZ τ) = (tateB τ : ℂ) := by
  obtain ⟨χ, hχ⟩ := exists_torusPartition τ
  rw [← formInner_combPartInl τ P, ArithCoh.Theta.formInner_indep _ (combPartInl τ P)
    (combPartInr τ χ hχ), formInner_combPartInr]

end ArithCoh.Jorgenson.Degeneration.PairZero
