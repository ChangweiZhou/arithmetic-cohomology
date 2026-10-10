module

public import RequestProject.SerreLambda.S3BSerreCechQuasiIso

/-!
# Actual finite bicomplex total acyclicity

The original bicomplex differential and genuine coproduct total are retained.
The finite coordinate argument applies to any bicomplex supported in finitely
many horizontal degrees, including the geometric double-Cech comparisons and
flat tensor rows. Its input is actual row exactness, not total acyclicity or a
quasi-isomorphism of totals.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.Mumford.FiniteBicomplexAcyclic

open ArithCoh.SerreLambda SerreCechTotalCoordinates

variable {R : Type} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ))

/-- The actual original row shifted to its total degrees, with its Koszul sign. -/
def diagonalRow (p : ℤ) : CochainComplex (ModuleCat R) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat R) (-p)).obj (K.X p)

theorem diagonalRow_d (k p : ℤ) :
    (diagonalRow K p).d k (k + 1) = p.negOnePow • innerStep K k p := by
  change (-p).negOnePow • _ = p.negOnePow • _
  rw [Int.negOnePow_neg]
  rfl

/-- Vanishing lower coordinates kills exactly the original horizontal contribution. -/
theorem differential_projection_of_lower_zero (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (k : ℤ) (q : Fin (N + 1)) (x : (K.total (.up ℤ)).X k)
    (hx : ∀ p : Fin (N + 1), p.val < q.val →
      (projection K k (p : ℤ)).hom x = 0) :
    (projection K (k + 1) (q : ℤ)).hom ((K.total (.up ℤ)).d k (k + 1) x) =
      (q : ℤ).negOnePow • (innerStep K k (q : ℤ)).hom
        ((projection K k (q : ℤ)).hom x) := by
  have hsum : (∑ p : Fin (N + 1),
      (outerStep K k (p : ℤ) ≫ inclusion K (k + 1) ((p : ℤ) + 1) ≫
        projection K (k + 1) (q : ℤ)).hom ((projection K k (p : ℤ)).hom x)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hpq : (p : ℤ) + 1 = (q : ℤ)
    · rw [hx p (by omega), map_zero]
    · rw [inclusion_projection_ne K (k + 1) ((p : ℤ) + 1) (q : ℤ) hpq]
      simp only [comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hsum
  have hd := congrArg (fun f => f.hom x) (d_projection_finite_explicit K N hzero k q)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, hsum, zero_add] using hd

/-- Actual row acyclicity proves acyclicity of the unchanged genuine finite total. -/
theorem total_acyclic_of_rows (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m))
    (hrows : ∀ p : Fin (N + 1), (K.X (p : ℤ)).Acyclic) :
    (K.total (.up ℤ)).Acyclic := by
  apply serreFiniteCech_acyclic (K.total (.up ℤ)) N
    (fun p => diagonalRow K (p : ℤ))
    (fun p k => (projection K k (p : ℤ)).hom)
    (fun p k => (inclusion K k (p : ℤ)).hom)
  · intro p k x
    have h := congrArg (fun f => f.hom x) (inclusion_projection_self K k (p : ℤ))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  · intro p q hpq k x
    have hne : (q : ℤ) ≠ (p : ℤ) := by
      intro h
      apply hpq
      apply Fin.ext
      omega
    have h := congrArg (fun f => f.hom x) (inclusion_projection_ne K k (q : ℤ) (p : ℤ) hne)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using h
  · intro k x hx
    change ∀ p : Fin (N + 1), (projection K k (p : ℤ)).hom x = 0 at hx
    have h := congrArg (fun f => f.hom x) (finite_reconstruction K N hzero k)
    simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply,
      LinearMap.comp_apply, hx, map_zero, Finset.sum_const_zero,
      ModuleCat.hom_id, LinearMap.id_apply] using h.symm
  · intro p k l x hx
    by_cases hkl : k + 1 = l
    · subst l
      rw [diagonalRow_d]
      exact differential_projection_of_lower_zero K N hzero k p x hx
    · rw [(K.total (.up ℤ)).shape k l hkl, (diagonalRow K (p : ℤ)).shape k l hkl]
      simp
  · intro p
    exact serreShift_acyclic R (K.X (p : ℤ)) (hrows p) (-(p : ℤ))

end ArithCoh.Mumford.FiniteBicomplexAcyclic
