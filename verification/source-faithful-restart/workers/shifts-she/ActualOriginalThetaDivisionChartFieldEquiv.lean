import ActualOriginalThetaDivisionChartField

/-! The marked function-field map is onto the SAME genuine QFieldX. The proof
uses nQ=G to recover the original x-line in its actual image. This is a field
identification only; normality/finite multiplication required by the affine
normalization chart are not asserted. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartFieldEquiv
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

def ambientMap : E.toAffine.FunctionField →ₐ[k] Ω E :=
  ((QFieldX E n).val.restrictScalars k).comp (functionFieldMap E n)

theorem ambientMap_x : ambientMap E n (xF E) = ptX (Qpt E n) := by
  change ((functionFieldMap E n (xF E) : QFieldX E n) : Ω E) = _
  rw [functionFieldMap_x]
  rfl

theorem ambientMap_y : ambientMap E n (yF E) = ptY (Qpt E n) := by
  change ((functionFieldMap E n (yF E) : QFieldX E n) : Ω E) = _
  rw [functionFieldMap_y]
  rfl

theorem divisionField_le_range : (QFieldX E n).restrictScalars k ≤
    (ambientMap E n).fieldRange := by
  let L := (ambientMap E n).fieldRange
  have hx : ptX (Qpt E n) ∈ L := ⟨xF E, ambientMap_x E n⟩
  have hy : ptY (Qpt E n) ∈ L := ⟨yF E, ambientMap_y E n⟩
  have hbase : xLine E ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact multiple_x_mem E n L hx hy
  change (IntermediateField.adjoin (xLine E)
    {ptX (Qpt E n), ptY (Qpt E n)}).restrictScalars k ≤ L
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_le_iff]
  refine ⟨hbase, ?_⟩
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact hx
  · exact hy

theorem functionFieldMap_surjective : Function.Surjective (functionFieldMap E n) := by
  intro z
  obtain ⟨f, hf⟩ := divisionField_le_range E n z.property
  exact ⟨f, Subtype.ext hf⟩

def markedFieldEquiv : E.toAffine.FunctionField ≃ₐ[k] QFieldX E n :=
  AlgEquiv.ofBijective (functionFieldMap E n)
    ⟨(functionFieldMap E n).injective, functionFieldMap_surjective E n⟩

theorem markedFieldEquiv_x : markedFieldEquiv E n (xF E) = divisionX E n :=
  functionFieldMap_x E n

theorem markedFieldEquiv_y : markedFieldEquiv E n (yF E) = divisionY E n :=
  functionFieldMap_y E n

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartFieldEquiv
