module

public import RequestProject.DRR.InsertionMaps.DeterminantDataPullbackCore
public import RequestProject.SerreLambda.IntegralDeterminantDataBasisChange
public import RequestProject.SerreLambda.SquareZeroIntegralDeterminantScalar

/-!
# Actual determinant maps with independently selected target data

The target rank is derived from the original integral equivalence. Only its
Fin index is reindexed. The map is the existing integralDeterminantEquiv
between the actual canonical lattices, with literal lattice_eq transports.
The final comparison needs only the square-zero equation for the actual
discrepancy f⁻¹(e-f); it assumes neither a scalar equation nor chosen-basis
equality nor vanishing of that discrepancy.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.DRR

variable {R K M N : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Rank equality is produced from the actual equivalence and the two bases. -/
theorem integralDeterminantData_rank_eq_of_equiv
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e : M ≃ₗ[R] N) : p.rank = q.rank :=
  integralDeterminantData_rank_eq p (q.pullback e)

/-- The independently chosen target basis with its index transported only. -/
def integralDeterminantDataEquivTargetBasis
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e : M ≃ₗ[R] N) : Module.Basis (Fin p.rank) K (K ⊗[R] N) :=
  q.basis.reindex (finCongr (integralDeterminantData_rank_eq_of_equiv p q e).symm)

theorem integralDeterminantDataEquivTargetBasis_detIdeal
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e : M ≃ₗ[R] N) :
    detIdeal (integralDeterminantDataEquivTargetBasis p q e) (canLattice R K N) =
      (q.lattice : Submodule R K) := by
  rw [integralDeterminantDataEquivTargetBasis, detIdeal_reindex, ← q.lattice_eq]

/-- The given integral equivalence acting on the two literal determinant lattices. -/
def integralDeterminantDataEquiv
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e : M ≃ₗ[R] N) :
    (p.lattice : Submodule R K) ≃ₗ[R] (q.lattice : Submodule R K) :=
  (LinearEquiv.ofEq (p.lattice : Submodule R K)
    (detIdeal p.basis (canLattice R K M)) p.lattice_eq).trans
      ((integralDeterminantEquiv p.basis (integralDeterminantDataEquivTargetBasis p q e)
        (baseChangeEquiv (K := K) e) (canLattice R K M) (canLattice R K N)
        (canLattice_map_baseChangeEquiv (K := K) e)).trans
        (LinearEquiv.ofEq _ _ (integralDeterminantDataEquivTargetBasis_detIdeal p q e)))

theorem integralDeterminantDataEquiv_apply
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e : M ≃ₗ[R] N) (x : (p.lattice : Submodule R K)) :
    (integralDeterminantDataEquiv p q e x : K) =
      determinantScalar p.basis (integralDeterminantDataEquivTargetBasis p q e)
        (baseChangeEquiv (K := K) e) * (x : K) := by
  simp only [integralDeterminantDataEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, integralDeterminantEquiv_apply]

variable [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M]

/-- A square-zero source shear preserves the entire actual determinant map,
including an independently selected target basis. -/
theorem integralDeterminantDataEquiv_precompose_squareZero
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (s : M →ₗ[R] M) (hs : s.comp s = 0)
    (a : M ≃ₗ[R] M) (ha : a.toLinearMap = LinearMap.id + s)
    (b : M ≃ₗ[R] N) :
    integralDeterminantDataEquiv p q (a.trans b) = integralDeterminantDataEquiv p q b := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [integralDeterminantDataEquiv_apply, integralDeterminantDataEquiv_apply]
  have hbc : baseChangeEquiv (K := K) (a.trans b) =
      (baseChangeEquiv (K := K) a).trans (baseChangeEquiv (K := K) b) :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) a b
  change determinantScalar p.basis (integralDeterminantDataEquivTargetBasis p q b)
      (baseChangeEquiv (K := K) (a.trans b)) * (x : K) = _
  rw [hbc, determinantScalar_trans p.basis p.basis,
    determinantScalar_one_add_squareZero p s hs a ha, mul_one]

/-- The full strict/forced determinant comparison from the actual discrepancy.
No factorization, scalar equality or vanishing of e-f is supplied. -/
theorem integralDeterminantDataEquiv_eq_of_squareZero_discrepancy
    (p : IntegralDeterminantData R K M) (q : IntegralDeterminantData R K N)
    (e f : M ≃ₗ[R] N)
    (hs : (f.symm.toLinearMap.comp (e.toLinearMap - f.toLinearMap)).comp
      (f.symm.toLinearMap.comp (e.toLinearMap - f.toLinearMap)) = 0) :
    integralDeterminantDataEquiv p q e = integralDeterminantDataEquiv p q f := by
  let s := f.symm.toLinearMap.comp (e.toLinearMap - f.toLinearMap)
  have ha : (e.trans f.symm).toLinearMap = LinearMap.id + s := by
    ext x
    simp [s, LinearMap.comp_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  have h := integralDeterminantDataEquiv_precompose_squareZero
    p q s hs (e.trans f.symm) ha f
  have he : (e.trans f.symm).trans f = e := by
    ext x
    simp
  rw [he] at h
  exact h

end ArithCoh.SerreLambda
