import LocalTemperedNativeCoverPoint

/-!
# The original division fields under actual multiplication

The lower division point is the actual multiple of the upper compatible
division point. Descending the upper point to its own actual generated
field proves that the lower coordinates lie in that SAME field. No field
inclusion or rational-map compatibility is a premise.

Draft pending scoped verification; chart-evaluation compatibility is the
next, separate statement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open WeierstrassCurve WeierstrassCurve.Affine AffOrbicurve
open Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverDivisionMap

open ActualOriginalThetaDivisionChartField

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]

private theorem ptX_map {F L : Type u} [Field F] [Field L]
    [Algebra k F] [Algebra k L] (f : F →ₐ[k] L) (P : (E⁄F).toAffine.Point) :
    ptX (Point.map (W' := E) (S := k) f P) = f (ptX P) := by
  cases P with
  | zero => exact (map_zero f).symm
  | some x y h => rfl

private theorem ptY_map {F L : Type u} [Field F] [Field L]
    [Algebra k F] [Algebra k L] (f : F →ₐ[k] L) (P : (E⁄F).toAffine.Point) :
    ptY (Point.map (W' := E) (S := k) f P) = f (ptY P) := by
  cases P with
  | zero => exact (map_zero f).symm
  | some x y h => rfl

/-- The actual compatible division fields have the original cover inclusion. -/
theorem divisionField_le {n ell ell' : ℕ} (hn : 0 < n)
    (hell : n * ell' = ell) (hell' : 0 < ell') :
    QFieldX E ell' ≤ QFieldX E ell := by
  have hmap : Point.map (W' := E) (S := k)
      ((QFieldX E ell).val.restrictScalars k) (n • divisionPoint E ell) = Qpt E ell' := by
    rw [map_nsmul, divisionPoint_map]
    exact (Qpt_of_compatible E (compatible_divSys_of_charZero E) hn hell hell').symm
  have hx : ptX (Qpt E ell') ∈ QFieldX E ell := by
    have he := (congrArg (fun P => ptX P) hmap).symm.trans
      (ptX_map E ((QFieldX E ell).val.restrictScalars k) (n • divisionPoint E ell))
    exact he.symm ▸ (ptX (n • divisionPoint E ell)).property
  have hy : ptY (Qpt E ell') ∈ QFieldX E ell := by
    have he := (congrArg (fun P => ptY P) hmap).symm.trans
      (ptY_map E ((QFieldX E ell).val.restrictScalars k) (n • divisionPoint E ell))
    exact he.symm ▸ (ptY (n • divisionPoint E ell)).property
  apply IntermediateField.adjoin_le_iff.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact hx
  · exact hy

/-- The resulting normalization map is the literal original ring inclusion. -/
def divisionRingMap {n ell ell' : ℕ} (hn : 0 < n)
    (hell : n * ell' = ell) (hell' : 0 < ell') :
    ActualOriginalThetaDivisionChartResidue.DivRing E ell' →+*
      ActualOriginalThetaDivisionChartResidue.DivRing E ell :=
  (AffOrbicurve.ringMap (xG E) (divisionField_le E hn hell hell')).toRingHom

theorem divisionRingMap_base {n ell ell' : ℕ} (hn : 0 < n)
    (hell : n * ell' = ell) (hell' : 0 < ell') (a : k) :
    divisionRingMap E hn hell hell' (algebraMap k _ a) = algebraMap k _ a := rfl

end Iut.SourceFaithful.LocalTemperedNativeCoverDivisionMap

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDivisionMap.divisionField_le
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDivisionMap.divisionRingMap_base
