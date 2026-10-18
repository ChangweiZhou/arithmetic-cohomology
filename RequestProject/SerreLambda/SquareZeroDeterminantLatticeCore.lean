module

public import RequestProject.SerreLambda.SquareZeroIntegralDeterminantScalar
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

/-!
# Square-zero shears on integral determinant lattices (generic core)

This module isolates the purely algebraic part of the DRR R31/R32
determinant-lattice leaves (`OriginalTwoOrderSquareZeroDeterminantLattice`,
`OriginalTwoOrderStrictForcedDeterminantScalar`,
`OriginalTwoOrderStrictForcedDeterminantLattice`,
`OriginalTwoOrderIndependentTargetDeterminant`).

Everything here is stated for an arbitrary finite module `M` over a Dedekind
domain `R` with fraction field `K` and arbitrary `IntegralDeterminantData`.
No geometry, freeness, or splitting is assumed.

* `integralDataLatticeEquiv p q e`: the genuine integral determinant-lattice
  map of an `R`-linear equivalence `e : M ≃ N`, in the coordinates of `p`
  and `q` (same rank index), built from `integralDeterminantEquiv` and
  `canLattice_map_baseChangeEquiv`.
* `squareZeroDeterminantLatticeEquiv_eq_refl`: for `e = id + S` with
  `S ∘ S = 0`, this lattice map is the identity of `p.lattice`.
* `strictForced_determinantScalar_eq`, `strictForced_latticeEquiv_eq`: if
  `a = (id + S) ≫ b`, then `a` and `b` have the same determinant scalar and
  the same integral lattice map, for every target datum `q` of the same rank.
* `forcedTarget_determinantScalar_one`: in the target datum transported along
  `b` itself (`p.pullback b.symm`), both scalars are one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open ArithCoh.DRR

variable {R K M N : Type*}
  [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N]

/-- The genuine integral determinant-lattice map of an `R`-linear
equivalence, in the coordinates of two determinant data of the same rank.
Its value on a lattice element `x` is `determinantScalar p.basis q.basis e_K * x`. -/
def integralDataLatticeEquiv
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N) (hr : q.rank = p.rank)
    (e : M ≃ₗ[R] N) :
    (p.lattice : Submodule R K) ≃ₗ[R] (q.lattice : Submodule R K) :=
  (LinearEquiv.ofEq _ _ p.lattice_eq).trans
    ((integralDeterminantEquiv p.basis (q.basis.reindex (finCongr hr))
      (baseChangeEquiv (K := K) e)
      (canLattice R K M) (canLattice R K N)
      (canLattice_map_baseChangeEquiv (K := K) e)).trans
      (LinearEquiv.ofEq _ _
        (q.lattice_eq.trans (detIdeal_reindex q.basis (finCongr hr)
          (canLattice R K N)).symm).symm))

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
/-- Coordinate formula for `integralDataLatticeEquiv`. -/
theorem integralDataLatticeEquiv_apply
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N) (hr : q.rank = p.rank)
    (e : M ≃ₗ[R] N) (x : (p.lattice : Submodule R K)) :
    ((integralDataLatticeEquiv p q hr e x : (q.lattice : Submodule R K)) : K) =
      determinantScalar p.basis (q.basis.reindex (finCongr hr))
        (baseChangeEquiv (K := K) e) * (x : K) := rfl

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
/-- Two integral equivalences with the same determinant scalar have the
same determinant-lattice map. -/
theorem integralDataLatticeEquiv_eq_of_scalar_eq
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N) (hr : q.rank = p.rank)
    (a b : M ≃ₗ[R] N)
    (h : determinantScalar p.basis (q.basis.reindex (finCongr hr))
        (baseChangeEquiv (K := K) a) =
      determinantScalar p.basis (q.basis.reindex (finCongr hr))
        (baseChangeEquiv (K := K) b)) :
    integralDataLatticeEquiv p q hr a = integralDataLatticeEquiv p q hr b := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [integralDataLatticeEquiv_apply, integralDataLatticeEquiv_apply, h]

/-- The integral determinant-lattice map of a square-zero shear `id + S`
is the identity of the lattice, not merely trivial in the Picard group. -/
theorem squareZeroDeterminantLatticeEquiv_eq_refl
    (p : IntegralDeterminantData R K M)
    (S : M →ₗ[R] M) (hS : S.comp S = 0)
    (e : M ≃ₗ[R] M) (he : e.toLinearMap = LinearMap.id + S) :
    integralDataLatticeEquiv p p rfl e =
      LinearEquiv.refl R (p.lattice : Submodule R K) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [integralDataLatticeEquiv_apply]
  simp only [finCongr_refl, Module.Basis.reindex_refl,
    determinantScalar_one_add_squareZero p S hS e he, one_mul,
    LinearEquiv.refl_apply]

/-- If `a = (id + S) ≫ b` with `S ∘ S = 0`, then `a` and `b` have the same
generic determinant scalar in every pair of bases. -/
theorem strictForced_determinantScalar_eq
    (p : IntegralDeterminantData R K M)
    (c : Module.Basis (Fin p.rank) K (K ⊗[R] N))
    (S : M →ₗ[R] M) (hS : S.comp S = 0)
    (sh : M ≃ₗ[R] M) (hsh : sh.toLinearMap = LinearMap.id + S)
    (a b : M ≃ₗ[R] N) (hab : a = sh.trans b) :
    determinantScalar p.basis c (baseChangeEquiv (K := K) a) =
      determinantScalar p.basis c (baseChangeEquiv (K := K) b) := by
  subst hab
  have hbc : baseChangeEquiv (K := K) (sh.trans b) =
      (baseChangeEquiv (K := K) sh).trans (baseChangeEquiv (K := K) b) :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) sh b
  rw [hbc, determinantScalar_trans p.basis p.basis c,
    determinantScalar_one_add_squareZero p S hS sh hsh, mul_one]

/-- Lattice-level form: `a = (id + S) ≫ b` induce literally the same integral
determinant-lattice map into any target datum of the same rank. -/
theorem strictForced_latticeEquiv_eq
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N) (hr : q.rank = p.rank)
    (S : M →ₗ[R] M) (hS : S.comp S = 0)
    (sh : M ≃ₗ[R] M) (hsh : sh.toLinearMap = LinearMap.id + S)
    (a b : M ≃ₗ[R] N) (hab : a = sh.trans b) :
    integralDataLatticeEquiv p q hr a = integralDataLatticeEquiv p q hr b := by
  apply integralDataLatticeEquiv_eq_of_scalar_eq
  exact strictForced_determinantScalar_eq (K := K) p
    (q.basis.reindex (finCongr hr)) S hS sh hsh a b hab

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
/-- In the target datum transported along `b` itself, the determinant scalar
of `b` is one. -/
theorem forcedTarget_determinantScalar_one
    (p : IntegralDeterminantData R K M) (b : M ≃ₗ[R] N) :
    determinantScalar p.basis (p.pullback b.symm).basis
      (baseChangeEquiv (K := K) b) = 1 := by
  change determinantScalar p.basis
    (p.basis.map (baseChangeEquiv (K := K) b.symm.symm))
      (baseChangeEquiv (K := K) b) = 1
  rw [LinearEquiv.symm_symm]
  exact determinantScalar_map_basis p.basis (baseChangeEquiv (K := K) b)

/-- Consequently the strict map `a = (id + S) ≫ b` also has scalar one in the
transported target datum. -/
theorem strictForcedTarget_determinantScalar_one
    (p : IntegralDeterminantData R K M)
    (S : M →ₗ[R] M) (hS : S.comp S = 0)
    (sh : M ≃ₗ[R] M) (hsh : sh.toLinearMap = LinearMap.id + S)
    (a b : M ≃ₗ[R] N) (hab : a = sh.trans b) :
    determinantScalar p.basis (p.pullback b.symm).basis
      (baseChangeEquiv (K := K) a) = 1 := by
  have h := strictForced_determinantScalar_eq (K := K) p
    (p.pullback b.symm).basis S hS sh hsh a b hab
  rw [h]
  exact forcedTarget_determinantScalar_one p b

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
/-- Determinant data on `R`-linearly equivalent modules have equal ranks.
This is the rank cast needed to compare an independently chosen target
datum with a transported one. -/
theorem IntegralDeterminantData.rank_eq_of_equiv
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N) (e : M ≃ₗ[R] N) :
    q.rank = p.rank := by
  have hp := Module.finrank_eq_card_basis p.basis
  have hq := Module.finrank_eq_card_basis q.basis
  have he := (baseChangeEquiv (K := K) e).finrank_eq
  simp only [Fintype.card_fin] at hp hq
  omega

/-- Strict and forced maps induce the same integral determinant-lattice map
into an arbitrary, independently chosen target datum (rank cast supplied by
`IntegralDeterminantData.rank_eq_of_equiv`). -/
theorem strictForced_independentTarget_latticeEquiv_eq
    (p : IntegralDeterminantData R K M)
    (q : IntegralDeterminantData R K N)
    (S : M →ₗ[R] M) (hS : S.comp S = 0)
    (sh : M ≃ₗ[R] M) (hsh : sh.toLinearMap = LinearMap.id + S)
    (a b : M ≃ₗ[R] N) (hab : a = sh.trans b) :
    integralDataLatticeEquiv p q (IntegralDeterminantData.rank_eq_of_equiv p q b) a =
      integralDataLatticeEquiv p q (IntegralDeterminantData.rank_eq_of_equiv p q b) b :=
  strictForced_latticeEquiv_eq p q _ S hS sh hsh a b hab

end ArithCoh.SerreLambda
