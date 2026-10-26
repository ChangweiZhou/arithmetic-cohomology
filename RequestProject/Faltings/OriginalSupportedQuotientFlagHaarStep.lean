import RequestProject.Faltings.ActualArithmeticChiHaar
import RequestProject.Faltings.OriginalSupportedQuotientFlagJacobian
import RequestProject.Faltings.ActualArithmeticChiCochainHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The Haar step of the original supported-Q coordinate flag. The only local
induction hypotheses are discreteness/fullness of the NEXT actual flag lattice.
The row image, real determinant and integral section are already fixed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical BigOperators
local macro "flagHaarRank%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedQuotientFlagMixedRow
    `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientFlagRowRank)
local macro "flagHaarProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.ActualArithmeticChiCochainHaar
    `ArithCoh.Faltings.ActualRR.cochain_covolume_prod)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (i : Fin (originalSupportedQDetData C E N hN).rank)

private abbrev flagLeftSpace := originalQuotientFlagMixedSpace C E N hN i.val
private abbrev flagNextSpace := originalQuotientFlagMixedSpace C E N hN (i.val + 1)
private abbrev flagIdealSpace := Fin 1 → mixedEmbedding.mixedSpace K
private abbrev flagLeft := originalQuotientFlagMixedLattice C E N hN i.val
private abbrev flagNext := originalQuotientFlagMixedLattice C E N hN (i.val + 1)
def originalQuotientFlagIdealMixedLattice :=
  LinearMap.range (originalQuotientFlagIdealMixed C E N hN i)
private abbrev flagIdeal := originalQuotientFlagIdealMixedLattice C E N hN i

private theorem flagConcat_function :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (originalQuotientFlagDetData C E N hN (i.val + 1)).rank =>
      mixedEmbedding.mixedSpace K)
      (finSumFinEquiv.trans (finCongr ((flagHaarRank%) C E N hN i)))) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (originalQuotientFlagDetData C E N hN i.val).rank ⊕ Fin 1 =>
        mixedEmbedding.mixedSpace K)).symm =
      ⇑(originalQuotientFlagMixedConcat C E N hN i) := by
  let e := finSumFinEquiv.trans (finCongr ((flagHaarRank%) C E N hN i))
  funext x j
  obtain ⟨k, rfl⟩ := e.surjective j
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  change Sum.rec x.1 x.2 k = Sum.elim x.1 x.2 (e.symm (e k))
  rw [e.symm_apply_apply]
  cases k <;> rfl

private theorem flagConcat_volumePreserving :
    MeasurePreserving (originalQuotientFlagMixedConcat C E N hN i) := by
  let e := finSumFinEquiv.trans (finCongr ((flagHaarRank%) C E N hN i))
  let X := fun _ : Fin (originalQuotientFlagDetData C E N hN (i.val + 1)).rank => mixedEmbedding.mixedSpace K
  have h := (volume_measurePreserving_piCongrLeft X e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun j => X (e j)))
  rw [flagConcat_function C E N hN i] at h
  exact h

private theorem flagConcat_bijective :
    Function.Bijective (originalQuotientFlagMixedConcat C E N hN i) := by
  let e := finSumFinEquiv.trans (finCongr ((flagHaarRank%) C E N hN i))
  let X := fun _ : Fin (originalQuotientFlagDetData C E N hN (i.val + 1)).rank => mixedEmbedding.mixedSpace K
  have h := (MeasurableEquiv.piCongrLeft X e).bijective.comp
    (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm.bijective
  rw [flagConcat_function C E N hN i] at h
  exact h

private theorem flagRealDet_ne_zero :
    LinearMap.det (originalQuotientFlagMixedCoordinateMap C E N hN i) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w (originalQuotientFlagDetScalar C E N hN i)) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr (originalQuotientFlagDetScalar_ne_zero C E N hN i)) _
  rw [← originalQuotientFlag_matrix_jacobian C E N hN i] at hp
  exact abs_pos.mp hp

private def flagMatrixEquiv : flagNextSpace C E N hN i ≃L[ℝ] flagNextSpace C E N hN i :=
  ((originalQuotientFlagMixedCoordinateMap C E N hN i).equivOfDetNeZero
    (flagRealDet_ne_zero C E N hN i)).toContinuousLinearEquiv

private def flagConcatEquiv :
    (flagLeftSpace C E N hN i × flagIdealSpace (K := K)) ≃L[ℝ] flagNextSpace C E N hN i :=
  (LinearEquiv.ofBijective (originalQuotientFlagMixedConcat C E N hN i)
    (flagConcat_bijective C E N hN i)).toContinuousLinearEquiv
private def flagSplitEquiv := (flagConcatEquiv C E N hN i).trans (flagMatrixEquiv C E N hN i)

private instance flagSpace_Haar (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (originalQuotientFlagMixedSpace C E N hN n)) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin (originalQuotientFlagDetData C E N hN n).rank) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagIdealSpace_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (flagIdealSpace (K := K))) := by
  exact @Measure.pi.isAddHaarMeasure
    (Fin 1) (fun _ => mixedEmbedding.mixedSpace K)
    inferInstance (fun _ => inferInstance)
    (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagSpace_Borel (n : ℕ) :
    BorelSpace (originalQuotientFlagMixedSpace C E N hN n) := by
  exact @Pi.borelSpace (Fin (originalQuotientFlagDetData C E N hN n).rank)
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagIdealSpace_Borel : BorelSpace (flagIdealSpace (K := K)) := by
  exact @Pi.borelSpace (Fin 1) (fun _ => mixedEmbedding.mixedSpace K) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
private instance flagProd_Borel : BorelSpace (flagLeftSpace C E N hN i × flagIdealSpace (K := K)) :=
  Prod.borelSpace
private instance flagProd_Haar :
    Measure.IsAddHaarMeasure (volume : Measure (flagLeftSpace C E N hN i × flagIdealSpace (K := K))) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private theorem flag_comap :
    ZLattice.comap ℝ (flagNext C E N hN i) (flagSplitEquiv C E N hN i).toLinearMap =
      (flagLeft C E N hN i).prod (flagIdeal C E N hN i) := by
  ext x
  change originalQuotientFlagMixedSplit C E N hN i x ∈
    Set.range (originalQuotientFlagMixed C E N hN (i.val + 1)) ↔ _
  rw [originalQuotientFlag_mixed_lattice_image C E N hN i]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have he : y = x := (flagSplitEquiv C E N hN i).injective hxy
    simpa only [he] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

section DescendingStep
variable [DiscreteTopology (flagNext C E N hN i)]
  [IsZLattice ℝ (flagNext C E N hN i)]

private instance flagProd_discrete :
    DiscreteTopology ((flagLeft C E N hN i).prod (flagIdeal C E N hN i)) := by
  rw [← flag_comap C E N hN i]
  infer_instance
private instance flagProd_isZLattice :
    IsZLattice ℝ ((flagLeft C E N hN i).prod (flagIdeal C E N hN i)) := by
  constructor
  have hs := IsZLattice.span_top (K := ℝ)
    (L := ZLattice.comap ℝ (flagNext C E N hN i) (flagSplitEquiv C E N hN i).toLinearMap)
  rwa [flag_comap C E N hN i] at hs

private instance flagLeft_discrete : DiscreteTopology (flagLeft C E N hN i) := by
  let f : flagLeft C E N hN i → (flagLeft C E N hN i).prod (flagIdeal C E N hN i) :=
    fun x => ⟨(x.val, 0), ⟨x.2, (flagIdeal C E N hN i).zero_mem⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)
private instance flagIdeal_discrete : DiscreteTopology (flagIdeal C E N hN i) := by
  let f : flagIdeal C E N hN i → (flagLeft C E N hN i).prod (flagIdeal C E N hN i) :=
    fun x => ⟨(0, x.val), ⟨(flagLeft C E N hN i).zero_mem, x.2⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.2) h)
private instance flagLeft_isZLattice :
    IsZLattice ℝ (E := flagLeftSpace C E N hN i) (flagLeft C E N hN i) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.fst ℝ
      (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))))
      (IsZLattice.span_top (K := ℝ) (L := (flagLeft C E N hN i).prod (flagIdeal C E N hN i)))
    have hi : (LinearMap.fst ℝ (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))) ''
        (SetLike.coe ((flagLeft C E N hN i).prod (flagIdeal C E N hN i))) =
        (SetLike.coe (flagLeft C E N hN i)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact ha
      · intro hx; exact ⟨(x,0), ⟨hx, (flagIdeal C E N hN i).zero_mem⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.fst ℝ (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.fst_surjective
        (R := ℝ) (M := flagLeftSpace C E N hN i) (M₂ := flagIdealSpace (K := K)))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h

private instance flagIdeal_isZLattice :
    IsZLattice ℝ (E := flagIdealSpace (K := K)) (flagIdeal C E N hN i) where
  span_top := by
    have h := congrArg (Submodule.map (LinearMap.snd ℝ
      (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))))
      (IsZLattice.span_top (K := ℝ) (L := (flagLeft C E N hN i).prod (flagIdeal C E N hN i)))
    have hi : (LinearMap.snd ℝ (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))) ''
        (SetLike.coe ((flagLeft C E N hN i).prod (flagIdeal C E N hN i))) =
        (SetLike.coe (flagIdeal C E N hN i)) := by
      ext x
      constructor
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩; exact hb
      · intro hx; exact ⟨(0,x), ⟨(flagLeft C E N hN i).zero_mem, hx⟩, rfl⟩
    have hr : LinearMap.range (LinearMap.snd ℝ (flagLeftSpace C E N hN i) (flagIdealSpace (K := K))) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.snd_surjective
        (R := ℝ) (M := flagLeftSpace C E N hN i) (M₂ := flagIdealSpace (K := K)))
    simpa only [Submodule.map_span, hi, Submodule.map_top, hr] using h


/-- The downward induction step supplies both actual lattice properties. -/
theorem originalQuotientFlag_previous_lattice :
    DiscreteTopology (originalQuotientFlagMixedLattice C E N hN i.val) ∧
      IsZLattice ℝ (originalQuotientFlagMixedLattice C E N hN i.val) :=
  ⟨inferInstance, inferInstance⟩

private theorem flagSplit_measurePreserving :
    MeasurePreserving (flagSplitEquiv C E N hN i)
      (ENNReal.ofReal |LinearMap.det (originalQuotientFlagMixedCoordinateMap C E N hN i)| • volume) volume := by
  let f := originalQuotientFlagMixedCoordinateMap C E N hN i
  have hf : LinearMap.det f ≠ 0 := flagRealDet_ne_zero C E N hN i
  have hm : MeasurePreserving (flagMatrixEquiv C E N hN i)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(flagMatrixEquiv C E N hN i).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hc : MeasurePreserving (flagConcatEquiv C E N hN i) := flagConcat_volumePreserving C E N hN i
  have hc' : MeasurePreserving (flagConcatEquiv C E N hN i)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hc.measurable, ?_⟩
    rw [Measure.map_smul, hc.map_eq]
  exact hm.comp hc'

/-- Exact actual flag Haar step, with only lattice induction hypotheses. -/
theorem originalQuotientFlagHaar_step :
    ZLattice.covolume (originalQuotientFlagMixedLattice C E N hN (i.val + 1)) volume =
      (∏ w : InfinitePlace K, (w (originalQuotientFlagDetScalar C E N hN i)) ^ w.mult) *
        ZLattice.covolume (originalQuotientFlagMixedLattice C E N hN i.val) volume *
        ZLattice.covolume (originalQuotientFlagIdealMixedLattice C E N hN i) volume := by
  let f := originalQuotientFlagMixedCoordinateMap C E N hN i
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal |LinearMap.det f| •
        (volume : Measure (flagLeftSpace C E N hN i × flagIdealSpace (K := K)))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (flagRealDet_ne_zero C E N hN i)))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap (flagNext C E N hN i) volume
    (ENNReal.ofReal |LinearMap.det f| • volume) (flagSplit_measurePreserving C E N hN i)
  rw [flag_comap C E N hN i] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _ (abs_pos.mpr (flagRealDet_ne_zero C E N hN i))] at hc
  have hp : ZLattice.covolume ((flagLeft C E N hN i).prod (flagIdeal C E N hN i)) volume =
      ZLattice.covolume (flagLeft C E N hN i) volume *
        ZLattice.covolume (flagIdeal C E N hN i) volume := by
    change ZLattice.covolume ((flagLeft C E N hN i).prod (flagIdeal C E N hN i))
      ((volume : Measure (flagLeftSpace C E N hN i)).prod (volume : Measure (flagIdealSpace (K := K)))) = _
    exact (flagHaarProduct%) (flagLeft C E N hN i) (flagIdeal C E N hN i) volume volume
  rw [hp, originalQuotientFlag_matrix_jacobian C E N hN i] at hc
  exact hc.symm.trans (mul_assoc _ _ _).symm

end DescendingStep
#print axioms originalQuotientFlag_previous_lattice
#print axioms originalQuotientFlagHaar_step
end ArithCoh.Faltings.RiemannRochConstruction
