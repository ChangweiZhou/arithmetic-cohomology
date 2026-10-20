import Iut.Anabelian.Genuine.Homs
import Mathlib.FieldTheory.AlgebraicClosure

/-!
The literal original division point and its affine coordinate map.  This file
does not assume the multiplication-cover normalization chart.  The field and
coordinates are the existing Genuine.QFieldX and Genuine.Qpt, not a new curve.
-/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartField
open WeierstrassCurve Polynomial Iut.Anabelian
open Iut.Anabelian.Genuine
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

theorem divisionPoint_ne_zero : Qpt E n ≠ 0 := by
  intro h
  have hn := effLevel_smul_Qpt E (compatible_divSys_of_charZero E) n
  rw [h, nsmul_zero] at hn
  exact Affine.Point.some_ne_zero _ hn.symm

theorem divisionPoint_some : ∃ h : (E⁄(Ω E)).toAffine.Nonsingular
    (ptX (Qpt E n)) (ptY (Qpt E n)),
    Qpt E n = Affine.Point.some _ _ h := by
  cases hQ : Qpt E n with
  | zero => exact (divisionPoint_ne_zero E n hQ).elim
  | some x y h => exact ⟨h, rfl⟩

def divisionX : QFieldX E n :=
  ⟨ptX (Qpt E n), IntermediateField.subset_adjoin _ _ (by simp)⟩

def divisionY : QFieldX E n :=
  ⟨ptY (Qpt E n), IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem divisionNonsingular : (E⁄(QFieldX E n)).toAffine.Nonsingular
    (divisionX E n) (divisionY E n) := by
  obtain ⟨h, _⟩ := divisionPoint_some E n
  exact (Affine.baseChange_nonsingular (W := E)
    (f := (QFieldX E n).val.restrictScalars k) Subtype.val_injective _ _).mp h

def divisionPoint : (E⁄(QFieldX E n)).toAffine.Point :=
  Affine.Point.some _ _ (divisionNonsingular E n)

theorem divisionPoint_map :
    Affine.Point.map (W' := E) (S := k) ((QFieldX E n).val.restrictScalars k)
      (divisionPoint E n) = Qpt E n := by
  obtain ⟨h, hQ⟩ := divisionPoint_some E n
  rw [hQ]
  rfl

theorem divisionPoint_multiple :
    Affine.Point.map (W' := E) (S := k) ((QFieldX E n).val.restrictScalars k)
      (effLevel n • divisionPoint E n) = genericPoint E := by
  rw [map_nsmul, divisionPoint_map, effLevel_smul_Qpt E
    (compatible_divSys_of_charZero E)]

-- A point whose two coordinates lie in a genuine intermediate field descends
-- to that field; every actual multiple therefore still has coordinates there.
theorem multiple_x_mem (L : IntermediateField k (Ω E))
    (hx : ptX (Qpt E n) ∈ L) (hy : ptY (Qpt E n) ∈ L) : xG E ∈ L := by
  obtain ⟨h, hQ⟩ := divisionPoint_some E n
  let i : L →ₐ[k] Ω E := L.val
  have hL : (E⁄L).toAffine.Nonsingular ⟨_, hx⟩ ⟨_, hy⟩ :=
    (Affine.baseChange_nonsingular (W := E) (f := i) Subtype.val_injective _ _).mp h
  let P : (E⁄L).toAffine.Point := Affine.Point.some _ _ hL
  have hP : Affine.Point.map (W' := E) (S := k) i P = Qpt E n := by
    rw [hQ]; rfl
  have hm : Affine.Point.map (W' := E) (S := k) i (effLevel n • P) =
      genericPoint E := by
    rw [map_nsmul, hP, effLevel_smul_Qpt E (compatible_divSys_of_charZero E)]
  cases hM : effLevel n • P with
  | zero =>
      rw [hM] at hm
      change (0 : Pt E) = genericPoint E at hm
      exact (Affine.Point.some_ne_zero _ hm.symm).elim
  | some x y hM' =>
      rw [hM] at hm
      exact (Affine.Point.some.inj hm).1 ▸ x.2

theorem divisionX_transcendental : Transcendental k (ptX (Qpt E n)) := by
  intro hx
  let L := algebraicClosure k (Ω E)
  have hxL : ptX (Qpt E n) ∈ L := mem_algebraicClosure_iff.mpr hx
  obtain ⟨h, _⟩ := divisionPoint_some E n
  have he := h.1
  rw [Affine.equation_iff] at he
  let x : L := ⟨ptX (Qpt E n), hxL⟩
  let b : L := algebraMap k L E.a₁ * x + algebraMap k L E.a₃
  let c : L := x ^ 3 + algebraMap k L E.a₂ * x ^ 2 +
    algebraMap k L E.a₄ * x + algebraMap k L E.a₆
  have hyInt : IsIntegral L (ptY (Qpt E n)) := by
    refine ⟨X ^ 2 + (C b * X - C c), monic_X_pow_add ?_, ?_⟩
    · refine (degree_sub_le _ _).trans_lt ?_
      exact max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num))
        (degree_C_le.trans_lt (by norm_num))
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        b, c, x, map_add, map_mul, map_pow, IntermediateField.algebraMap_apply]
      change ptY (Qpt E n) ^ 2 +
        ((algebraMap k (Ω E) E.a₁ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₃) *
          ptY (Qpt E n) - (ptX (Qpt E n) ^ 3 +
          algebraMap k (Ω E) E.a₂ * ptX (Qpt E n) ^ 2 +
          algebraMap k (Ω E) E.a₄ * ptX (Qpt E n) + algebraMap k (Ω E) E.a₆)) = 0
      simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
      simpa only [add_mul, add_sub_assoc, ← add_assoc] using sub_eq_zero.mpr he
  have hyL : ptY (Qpt E n) ∈ L :=
    mem_algebraicClosure_iff'.mpr (isIntegral_trans (R := k) (A := L)
      (ptY (Qpt E n)) hyInt)
  exact transcendental_xG E
    (mem_algebraicClosure_iff.mp (multiple_x_mem E n L hxL hyL))

def coordinateMap : E.toAffine.CoordinateRing →ₐ[k] QFieldX E n :=
  AdjoinRoot.liftAlgHom E.toAffine.polynomial (aeval (divisionX E n))
    (divisionY E n) (by
      have h := (divisionNonsingular E n).1
      rw [Affine.equation_iff] at h
      simp only [Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
        eval₂_X, eval₂_C]
      change divisionY E n ^ 2 +
        (algebraMap k (QFieldX E n) E.a₁ * divisionX E n +
          algebraMap k (QFieldX E n) E.a₃) * divisionY E n -
        (divisionX E n ^ 3 + algebraMap k (QFieldX E n) E.a₂ * divisionX E n ^ 2 +
          algebraMap k (QFieldX E n) E.a₄ * divisionX E n +
          algebraMap k (QFieldX E n) E.a₆) = 0
      simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
      simpa only [add_mul, ← add_assoc] using sub_eq_zero.mpr h)

theorem coordinateMap_x : coordinateMap E n (Affine.CoordinateRing.mk E.toAffine (C X)) =
    divisionX E n := by
  rw [coordinateMap, AdjoinRoot.liftAlgHom_mk]
  simp

theorem coordinateMap_y : coordinateMap E n (Affine.CoordinateRing.mk E.toAffine X) =
    divisionY E n := by
  rw [coordinateMap, AdjoinRoot.liftAlgHom_mk]
  simp

theorem coordinateMap_poly (p : k[X]) :
    coordinateMap E n (algebraMap k[X] E.toAffine.CoordinateRing p) =
      aeval (divisionX E n) p := by
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ p

theorem coordinateMap_injective : Function.Injective (coordinateMap E n) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := k[X])
  ext p
  change coordinateMap E n (algebraMap k[X] E.toAffine.CoordinateRing p) = 0 ↔ p = 0
  rw [coordinateMap_poly]
  have ht : Transcendental k (divisionX E n) := by
    intro h
    exact divisionX_transcendental E n
      (h.algHom ((QFieldX E n).val.restrictScalars k))
  exact ⟨fun h => (transcendental_iff_injective.mp ht)
    (h.trans (map_zero _).symm), fun h => h ▸ map_zero _⟩

def functionFieldMap : E.toAffine.FunctionField →ₐ[k] QFieldX E n :=
  IsFractionRing.liftAlgHom (coordinateMap_injective E n)

theorem functionFieldMap_x : functionFieldMap E n (xF E) = divisionX E n := by
  rw [xF, functionFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact coordinateMap_x E n

theorem functionFieldMap_y : functionFieldMap E n (yF E) = divisionY E n := by
  rw [yF, functionFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact coordinateMap_y E n

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartField
