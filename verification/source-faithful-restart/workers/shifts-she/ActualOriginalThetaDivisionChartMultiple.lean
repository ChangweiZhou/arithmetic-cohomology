import ActualOriginalThetaDivisionChartFieldEquiv

/-! Step 3 of NORMALIZATION_CHART_CONSTRUCTION.txt.  Under the marked field
identification `k(E) ≃ QFieldX E n` (xF ↦ x(Qpt), yF ↦ y(Qpt)), the generic
point of the ORIGINAL curve over its own function field is sent to the literal
division point, and its `effLevel n`-th multiple is sent to the original generic
point.  Consequently the original `xG` is the image of `x([effLevel n] G_{k(E)})`:
the multiplication map, not `x(Q)`.  No normality, integrality or chart is
asserted here. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartMultiple
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartFieldEquiv
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

instance functionField_isElliptic : (E⁄E.toAffine.FunctionField).IsElliptic :=
  inferInstanceAs (E.map _).IsElliptic

omit [CharZero k] in
theorem genericNonsingularFF :
    (E⁄E.toAffine.FunctionField).toAffine.Nonsingular (xF E) (yF E) :=
  (Affine.equation_iff_nonsingular).mp (equation_xF_yF E)

/-- The generic point `(x, y)` of the original curve over its own function field. -/
def genericFF : (E⁄E.toAffine.FunctionField).toAffine.Point :=
  Affine.Point.some _ _ (genericNonsingularFF E)

theorem functionFieldMap_generic :
    Affine.Point.map (W' := E) (S := k) (functionFieldMap E n) (genericFF E) =
      divisionPoint E n := by
  rw [genericFF, Affine.Point.map_some, divisionPoint]
  congr 1
  · exact functionFieldMap_x E n
  · exact functionFieldMap_y E n

theorem markedFieldEquiv_generic :
    Affine.Point.map (W' := E) (S := k) (markedFieldEquiv E n).toAlgHom (genericFF E) =
      divisionPoint E n :=
  functionFieldMap_generic E n

theorem ambientMap_generic :
    Affine.Point.map (W' := E) (S := k) (ambientMap E n) (genericFF E) = Qpt E n := by
  rw [ambientMap, ← Affine.Point.map_map, functionFieldMap_generic, divisionPoint_map]

/-- The `effLevel n`-th multiple of the generic point over `k(E)` is sent to the original
generic point `G` of `E(Ω)`. -/
theorem ambientMap_generic_multiple :
    Affine.Point.map (W' := E) (S := k) (ambientMap E n) (effLevel n • genericFF E) =
      genericPoint E := by
  rw [map_nsmul, ambientMap_generic, effLevel_smul_Qpt E (compatible_divSys_of_charZero E)]

theorem generic_multiple_ne_zero : effLevel n • genericFF E ≠ 0 := by
  intro h
  have hm := ambientMap_generic_multiple E n
  rw [h, map_zero] at hm
  exact Affine.Point.some_ne_zero _ hm.symm

/-- **The original `x`-coordinate is `x([effLevel n] G)`** under the marked identification. -/
theorem ambientMap_x_multiple :
    ambientMap E n (ptX (effLevel n • genericFF E)) = xG E := by
  have hm := ambientMap_generic_multiple E n
  cases hP : effLevel n • genericFF E with
  | zero => exact (generic_multiple_ne_zero E n hP).elim
  | some x y h =>
      rw [hP, Affine.Point.map_some] at hm
      exact (Affine.Point.some.inj hm).1

theorem ambientMap_y_multiple :
    ambientMap E n (ptY (effLevel n • genericFF E)) = yG E := by
  have hm := ambientMap_generic_multiple E n
  cases hP : effLevel n • genericFF E with
  | zero => exact (generic_multiple_ne_zero E n hP).elim
  | some x y h =>
      rw [hP, Affine.Point.map_some] at hm
      exact (Affine.Point.some.inj hm).2

theorem markedFieldEquiv_x_multiple :
    ((markedFieldEquiv E n (ptX (effLevel n • genericFF E)) : QFieldX E n) : Ω E) = xG E :=
  ambientMap_x_multiple E n

theorem markedFieldEquiv_y_multiple :
    ((markedFieldEquiv E n (ptY (effLevel n • genericFF E)) : QFieldX E n) : Ω E) = yG E :=
  ambientMap_y_multiple E n

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartMultiple
