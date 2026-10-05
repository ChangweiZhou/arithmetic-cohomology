module

public import RequestProject.SerreLambda.CommonTwistTotalColumns

/-! Explicit finite coordinates from the actual common Laurent total to the
actual sheaf-Cech total. The Koszul sign is fixed by the two original
differentials, and the inverse uses genuine column insertion. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- Interchange of the original primal total convention and Cech-first total. -/
def commonTwistTotalPrimalSign (j p : ℤ) : ℤˣ := (j * p).negOnePow

@[simp] theorem commonTwistTotalPrimalSign_zero_left (p : ℤ) :
    commonTwistTotalPrimalSign 0 p = 1 := by simp [commonTwistTotalPrimalSign]

/-- The original vertical factor (-1)^j is canceled by the changed Cech degree. -/
theorem commonTwistTotalPrimalSign_vertical (j p : ℤ) :
    commonTwistTotalPrimalSign j (p + 1) * j.negOnePow = commonTwistTotalPrimalSign j p := by
  unfold commonTwistTotalPrimalSign
  rw [show j * (p + 1) = j * p + j by ring, Int.negOnePow_add,
    mul_assoc, Int.units_mul_self, mul_one]

/-- The unsigned original horizontal step becomes the exact Cech-degree sign. -/
theorem commonTwistTotalPrimalSign_horizontal (j p : ℤ) :
    commonTwistTotalPrimalSign (j + 1) p = p.negOnePow * commonTwistTotalPrimalSign j p := by
  unfold commonTwistTotalPrimalSign
  rw [show (j + 1) * p = p + j * p by ring, Int.negOnePow_add]

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The actual negative-degree extension coordinates followed by original Cech. -/
def commonTwistTotalComponentEquiv (k : ℤ) (p : Fin (N + 1)) (hp : k - (p : ℤ) ≤ 0) :
    serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p ≃ₗ[R]
      actualModuleCochains (commonTwistTerm R N F G f ((p : ℤ) - k).toNat) p.val :=
  (HomologicalComplex.Hom.isoApp ((serreSheafCechFunctor R N).mapIso
    ((commonTwistTotalSheafChain R N F G f).extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f ((p : ℤ) - k).toNat = k - (p : ℤ) from
        by change -(((p : ℤ) - k).toNat : ℤ) = k - (p : ℤ); omega))) p.val).toLinearEquiv

/-- Positive sheaf degrees are actual zero objects in the extension. -/
theorem commonTwistTotalComponent_isZero (k : ℤ) (p : Fin (N + 1))
    (hp : 0 < k - (p : ℤ)) :
    IsZero (serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) := by
  have hz : IsZero ((commonTwistTotalSheafComplex R N F G f).X (k - (p : ℤ))) := by
    apply (commonTwistTotalSheafChain R N F G f).isZero_extend_X ComplexShape.embeddingDownNat
    intro m
    change -(m : ℤ) ≠ k - (p : ℤ)
    omega
  exact (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) p.val).map_isZero
    ((serreSheafCechFunctor R N).map_isZero hz)

open scoped Classical in
/-- Extract the actual sheaf component, with the forced Koszul normalization. -/
def commonTwistTotalToComponent (k : ℤ) (p : Fin (N + 1)) :
    (commonTwistTotalCech R N F G f hN).X k →ₗ[R]
      serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p :=
  if hp : k - (p : ℤ) ≤ 0 then
    (commonTwistTotalComponentEquiv R N F G f k p hp).symm.toLinearMap.comp
      ((commonTwistTotalPrimalSign (k - (p : ℤ)) p : ℤ) •
        commonTwistColumnActual R N F G f hN ((p : ℤ) - k).toNat p.val k (by omega))
  else 0

open scoped Classical in
/-- Reconstruct the same actual component by inserting its genuine Laurent column. -/
def commonTwistTotalFromComponent (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p →ₗ[R]
      (commonTwistTotalCech R N F G f hN).X k :=
  if hp : k - (p : ℤ) ≤ 0 then
    ((commonTwistTotalPrimalSign (k - (p : ℤ)) p : ℤ) •
      commonTwistTotalColumnInsert R N F G f hN ((p : ℤ) - k).toNat p.val k (by omega)).comp
        (commonTwistTotalComponentEquiv R N F G f k p hp).toLinearMap
  else 0

/-- The two forced signs cancel on every actual component. -/
theorem commonTwistTotalToFromComponent (k : ℤ) (p : Fin (N + 1))
    (c : serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) :
    commonTwistTotalToComponent R N F G f hN k p
      (commonTwistTotalFromComponent R N F G f hN k p c) = c := by
  classical
  by_cases hp : k - (p : ℤ) ≤ 0
  · simp only [commonTwistTotalToComponent, commonTwistTotalFromComponent, dif_pos hp,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_toLinearMap, map_zsmul,
      smul_smul, Int.units_coe_mul_self, one_smul]
    exact (congrArg (fun z => (commonTwistTotalComponentEquiv R N F G f k p hp).symm z)
      (commonTwistColumnActual_insert R N F G f hN ((p : ℤ) - k).toNat p.val k (by omega)
        ((commonTwistTotalComponentEquiv R N F G f k p hp) c))).trans
      ((commonTwistTotalComponentEquiv R N F G f k p hp).symm_apply_apply c)
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistTotalComponent_isZero R N F G f k p (by omega))
    exact Subsingleton.elim _ _

/-- Different Cech components occupy different original Laurent columns. -/
theorem commonTwistTotalToFromComponent_ne (k : ℤ) (p q : Fin (N + 1)) (hpq : p ≠ q)
    (c : serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k q) :
    commonTwistTotalToComponent R N F G f hN k p
      (commonTwistTotalFromComponent R N F G f hN k q c) = 0 := by
  classical
  by_cases hp : k - (p : ℤ) ≤ 0
  · by_cases hq : k - (q : ℤ) ≤ 0
    · have hm : ((p : ℤ) - k).toNat ≠ ((q : ℤ) - k).toNat := by
        intro h
        apply hpq
        apply Fin.ext
        omega
      simp only [commonTwistTotalToComponent, commonTwistTotalFromComponent, dif_pos hp, dif_pos hq,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_toLinearMap, map_zsmul,
        commonTwistTotalColumnActual_insert_other R N F G f hN _ _ _ _ k _ _ hm,
        smul_zero, map_zero]
    · simp only [commonTwistTotalFromComponent, dif_neg hq, LinearMap.zero_apply, map_zero]
  · simp only [commonTwistTotalToComponent, dif_neg hp, LinearMap.zero_apply]

/-- Reconstruction has no coefficient in a different original column. -/
theorem commonTwistTotalFromComponent_other (k : ℤ) (p : Fin (N + 1)) (j : ℤ)
    (hj : j ≠ k - (p : ℤ))
    (c : serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) (l : ℕ) :
    (commonTwistTotalFromComponent R N F G f hN k p c).1 j l = 0 := by
  classical
  by_cases hp : k - (p : ℤ) ≤ 0
  · have hj' : j ≠ -(((p : ℤ) - k).toNat : ℤ) := by omega
    simp only [commonTwistTotalFromComponent, dif_pos hp, LinearMap.comp_apply,
      LinearMap.smul_apply]
    change (commonTwistTotalPrimalSign (k - (p : ℤ)) p : ℤ) •
      (commonTwistTotalColumnInsert R N F G f hN ((p : ℤ) - k).toNat p.val k
        (by omega) ((commonTwistTotalComponentEquiv R N F G f k p hp) c)).1 j l = 0
    rw [commonTwistTotalColumnInsert_other R N F G f hN _ _ k _ _ hj' l,
      smul_zero]
  · simp only [commonTwistTotalFromComponent, dif_neg hp, LinearMap.zero_apply,
      Submodule.coe_zero, Pi.zero_apply]

/-- Extraction followed by insertion recovers the original coefficient. -/
theorem commonTwistTotalFromToComponent_same (k : ℤ) (p : Fin (N + 1))
    (hp : k - (p : ℤ) ≤ 0) (x : (commonTwistTotalCech R N F G f hN).X k) (l : ℕ) :
    (commonTwistTotalFromComponent R N F G f hN k p
      (commonTwistTotalToComponent R N F G f hN k p x)).1 (k - (p : ℤ)) l =
        x.1 (k - (p : ℤ)) l := by
  classical
  have he : -(((p : ℤ) - k).toNat : ℤ) = k - (p : ℤ) := by omega
  simp only [commonTwistTotalFromComponent, commonTwistTotalToComponent, dif_pos hp,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  simpa only [he] using
    commonTwistTotalColumnInsert_actual_same R N F G f hN
      ((p : ℤ) - k).toNat p.val k (by omega) x l

/-- Finite Cech support reconstructs every original all-column cochain. -/
theorem commonTwistTotalFromToComponents (k : ℤ)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    (∑ p : Fin (N + 1), commonTwistTotalFromComponent R N F G f hN k p
      (commonTwistTotalToComponent R N F G f hN k p x)) = x := by
  classical
  apply Subtype.ext
  funext j l
  let e : (commonTwistTotalCech R N F G f hN).X k →ₗ[R]
      (constSys (Fin (N + 1)) R).Cochain :=
    { toFun := fun z => z.1 j l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change e (∑ p : Fin (N + 1), commonTwistTotalFromComponent R N F G f hN k p
    (commonTwistTotalToComponent R N F G f hN k p x)) = e x
  rw [map_sum]
  change (∑ p : Fin (N + 1), (commonTwistTotalFromComponent R N F G f hN k p
    (commonTwistTotalToComponent R N F G f hN k p x)).1 j l) = x.1 j l
  by_cases hj : j ≤ 0 ∧ 0 ≤ k - j ∧ k - j ≤ (N : ℤ)
  · let p : Fin (N + 1) := ⟨(k - j).toNat, by omega⟩
    have hp : (p : ℤ) = k - j := by
      change ((k - j).toNat : ℤ) = k - j
      exact Int.toNat_of_nonneg hj.2.1
    rw [Finset.sum_eq_single p]
    · have he : j = k - (p : ℤ) := by omega
      rw [he]
      exact commonTwistTotalFromToComponent_same R N F G f hN k p (by omega) x l
    · intro q hq hqp
      exact commonTwistTotalFromComponent_other R N F G f hN k q j (by
        intro he
        apply hqp
        apply Fin.ext
        omega) _ l
    · simp
  · have hx : x.1 j l = 0 := by
      by_cases hl : l < commonTwistRank R N F G f j
      · have hj0 : j ≤ 0 := by
          by_contra h
          simp [commonTwistRank, h] at hl
        have hm := (x.2 j l).1 hl
        by_cases hk : k - j < 0
        · exact eq_zero_of_mem_laurentTerm_neg hm hk
        · exact eq_zero_of_mem_laurentTerm_gt hm (by omega)
      · exact (x.2 j l).2 hl
    rw [hx]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : k - (p : ℤ) ≤ 0
    · exact commonTwistTotalFromComponent_other R N F G f hN k p j (by omega) _ l
    · simp only [commonTwistTotalFromComponent, dif_neg hp, LinearMap.zero_apply,
        Submodule.coe_zero, Pi.zero_apply]

/-- Genuine finite coordinates, with an explicit inverse and the fixed signs. -/
def commonTwistTotalComponentsEquiv (k : ℤ) :
    (commonTwistTotalCech R N F G f hN).X k ≃ₗ[R]
      (∀ p : Fin (N + 1), serreCechComponent R N (commonTwistTotalSheafComplex R N F G f) k p) where
  toFun x p := commonTwistTotalToComponent R N F G f hN k p x
  invFun c := ∑ p, commonTwistTotalFromComponent R N F G f hN k p (c p)
  left_inv := commonTwistTotalFromToComponents R N F G f hN k
  right_inv c := by
    classical
    funext p
    change commonTwistTotalToComponent R N F G f hN k p
      (∑ q, commonTwistTotalFromComponent R N F G f hN k q (c q)) = c p
    rw [map_sum, Finset.sum_eq_single p]
    · exact commonTwistTotalToFromComponent R N F G f hN k p (c p)
    · intro q hq hqp
      exact commonTwistTotalToFromComponent_ne R N F G f hN k p q hqp.symm (c q)
    · simp
  map_add' x y := by
    funext p
    exact map_add (commonTwistTotalToComponent R N F G f hN k p) x y
  map_smul' r x := by
    funext p
    exact map_smul (commonTwistTotalToComponent R N F G f hN k p) r x

/-- Degreewise identification with the genuine sheaf-Cech coproduct total.
Differential compatibility is a separate requirement for a cochain iso. -/
def commonTwistTotalEquiv (k : ℤ) :
    (commonTwistTotalCech R N F G f hN).X k ≃ₗ[R]
      (serreCechTotal R N (commonTwistTotalSheafComplex R N F G f)).X k :=
  (commonTwistTotalComponentsEquiv R N F G f hN k).trans
    (serreCechTotalComponentsEquiv R N (commonTwistTotalSheafComplex R N F G f) k).symm

/-- Readback in each actual coproduct coordinate. -/
theorem commonTwistTotalEquiv_projection (k : ℤ) (p : Fin (N + 1))
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    (serreCechComponentProjection R N (commonTwistTotalSheafComplex R N F G f) k p).hom
      (commonTwistTotalEquiv R N F G f hN k x) =
        commonTwistTotalToComponent R N F G f hN k p x := by
  exact congrFun (LinearEquiv.apply_symm_apply
    (serreCechTotalComponentsEquiv R N (commonTwistTotalSheafComplex R N F G f) k)
    (commonTwistTotalComponentsEquiv R N F G f hN k x)) p

end ArithCoh.SerreLambda
