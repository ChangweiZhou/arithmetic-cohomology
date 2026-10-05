module

public import RequestProject.SerreLambda.IntegralDualNaturality
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-!
# Coordinate identities for actual reversed-dual determinant transport

The scalar identities below retain both product permutations and the actual
inverse transpose. They are the sign-sensitive linear algebra used to compare
the normalized integral cone transport with reversal.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open DRR

section DualDeterminants
variable {K A B C D : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Transposition preserves the exact coordinate determinant when the
reference bases are the evaluation-normalized dual bases. -/
theorem determinantScalar_dualMap (a : Module.Basis ι K A)
    (b : Module.Basis ι K B) (e : A ≃ₗ[K] B) :
    determinantScalar b.dualBasis a.dualBasis e.dualMap =
      determinantScalar a b e := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : a.dualBasis.toMatrix (fun i => e.dualMap (b.dualBasis i)) =
      (b.toMatrix (fun i => e (a i))).transpose := by
    ext i j
    simp [Module.Basis.toMatrix_apply, Module.Basis.dualBasis_apply,
      Matrix.transpose_apply]
  rw [hm, Matrix.det_transpose]

/-- Reindexing the dual basis reindexes the original basis by the same
permutation; it introduces no hidden rescaling. -/
theorem dualBasis_reindex (a : Module.Basis ι K A) (e : ι ≃ κ) :
    (a.reindex e).dualBasis = a.dualBasis.reindex e := by
  apply DFunLike.ext
  intro i
  apply LinearMap.ext
  intro x
  simp [Module.Basis.dualBasis_apply, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex]

/-- The evaluation dual of an ordered product basis is the product of the
evaluation dual bases followed by the canonical product-dual map. -/
theorem dualBasis_prod (a : Module.Basis ι K A) (b : Module.Basis κ K B) :
    (a.prod b).dualBasis =
      (a.dualBasis.prod b.dualBasis).map (Module.dualProdDualEquivDual K A B) := by
  apply DFunLike.ext
  rintro (i | i)
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [Module.Basis.dualBasis_apply]
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [Module.Basis.dualBasis_apply]

theorem dualBasis_finProdBasis {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) :
    (finProdBasis a b).dualBasis =
      (finProdBasis a.dualBasis b.dualBasis).map
        (Module.dualProdDualEquivDual K A B) := by
  rw [finProdBasis, dualBasis_reindex, dualBasis_prod]
  apply DFunLike.ext
  intro i
  simp [finProdBasis, Module.Basis.reindex_apply]

/-- Simultaneously identifying both vector spaces preserves the coordinate
determinant, with the displayed source and target bases transported too. -/
theorem determinantScalar_map_conjugate
    (a : Module.Basis ι K A) (b : Module.Basis ι K B)
    (ea : A ≃ₗ[K] C) (eb : B ≃ₗ[K] D) (e : A ≃ₗ[K] B) :
    determinantScalar (a.map ea) (b.map eb) ((ea.symm.trans e).trans eb) =
      determinantScalar a b e := by
  unfold determinantScalar
  rw [Module.Basis.det_map]
  congr 1
  funext i
  simp

/-- The dual determinant identity permits the finite ranks to be recorded
separately. The only reindexing is the literal equality of the ranks. -/
theorem determinantScalar_fin_dualMap {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (h : m = n) (e : A ≃ₗ[K] B) :
    determinantScalar (b.dualBasis.reindex (finCongr h.symm)) a.dualBasis e.dualMap =
      determinantScalar (a.reindex (finCongr h)) b e := by
  subst n
  simpa using determinantScalar_dualMap a b e

/-- The coordinate formula for a map between transported bases. -/
theorem determinantScalar_map_coordinates
    (a : Module.Basis ι K A) (b : Module.Basis ι K B)
    (ea : A ≃ₗ[K] C) (eb : B ≃ₗ[K] D) (e : C ≃ₗ[K] D) :
    determinantScalar (a.map ea) (b.map eb) e =
      determinantScalar a b ((ea.trans e).trans eb.symm) := by
  unfold determinantScalar
  rw [Module.Basis.det_map]
  rfl

/-- Transpose between the two ordered product duals, without reversal of
the product factors. -/
def productDualEquiv (e : (A × B) ≃ₗ[K] C × D) :
    (Module.Dual K C × Module.Dual K D) ≃ₗ[K]
      Module.Dual K A × Module.Dual K B :=
  ((Module.dualProdDualEquivDual K C D).trans e.dualMap).trans
    (Module.dualProdDualEquivDual K A B).symm

/-- The exact product-coordinate transpose formula. -/
theorem determinantScalar_fin_productDual {m n r s : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (d : Module.Basis (Fin s) K D)
    (h : m + n = r + s) (e : (A × B) ≃ₗ[K] C × D) :
    determinantScalar
      ((finProdBasis c.dualBasis d.dualBasis).reindex (finCongr h.symm))
      (finProdBasis a.dualBasis b.dualBasis) (productDualEquiv e) =
    determinantScalar ((finProdBasis a b).reindex (finCongr h))
      (finProdBasis c d) e := by
  have hd := determinantScalar_fin_dualMap (finProdBasis a b) (finProdBasis c d) h e
  have hb : (finProdBasis c d).dualBasis.reindex (finCongr h.symm) =
      ((finProdBasis c.dualBasis d.dualBasis).reindex (finCongr h.symm)).map
        (Module.dualProdDualEquivDual K C D) := by
    rw [dualBasis_finProdBasis]
    apply DFunLike.ext
    intro i
    simp [Module.Basis.reindex_apply]
  rw [hb, dualBasis_finProdBasis, determinantScalar_map_coordinates] at hd
  exact hd

/-- Reversal is inverse transposition followed by the two visible product
permutations. -/
theorem reversedDualProd_eq (e : (A × B) ≃ₗ[K] C × D) :
    reversedDualProd e =
      (LinearEquiv.prodComm K (Module.Dual K B) (Module.Dual K A)).trans
        ((productDualEquiv e.symm).trans
          (LinearEquiv.prodComm K (Module.Dual K C) (Module.Dual K D))) := rfl

/-- The raw inverse-transpose determinant has precisely the two block
exchange signs. This includes unequal term dimensions. -/
theorem determinantScalar_fin_reversedDualProd {m n r s : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (d : Module.Basis (Fin s) K D)
    (h : m + n = r + s) (e : (A × B) ≃ₗ[K] C × D) :
    determinantScalar
      ((finProdBasis b.dualBasis a.dualBasis).reindex
        (finCongr ((Nat.add_comm n m).trans (h.trans (Nat.add_comm r s)))))
      (finProdBasis d.dualBasis c.dualBasis) (reversedDualProd e) =
      (-1 : K) ^ (m * n + r * s) *
        determinantScalar ((finProdBasis c d).reindex (finCongr h.symm))
          (finProdBasis a b) e.symm := by
  rw [reversedDualProd_eq,
    determinantScalar_fin_trans
      (finProdBasis b.dualBasis a.dualBasis)
      (finProdBasis a.dualBasis b.dualBasis)
      (finProdBasis d.dualBasis c.dualBasis)
      (Nat.add_comm n m) (h.trans (Nat.add_comm r s)),
    determinantScalar_fin_trans
      (finProdBasis a.dualBasis b.dualBasis)
      (finProdBasis c.dualBasis d.dualBasis)
      (finProdBasis d.dualBasis c.dualBasis) h (Nat.add_comm r s),
    determinantScalar_finProdBasis_prodComm,
    determinantScalar_finProdBasis_prodComm,
    determinantScalar_fin_productDual c d a b h.symm e.symm]
  rw [pow_add, Nat.mul_comm n m]
  ring

/-- Multiplying the raw reversed-dual scalar by the original scalar leaves
exactly the two block exchange signs. -/
theorem determinantScalar_fin_reversedDualProd_mul {m n r s : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (d : Module.Basis (Fin s) K D)
    (h : m + n = r + s) (e : (A × B) ≃ₗ[K] C × D) :
    determinantScalar
      ((finProdBasis b.dualBasis a.dualBasis).reindex
        (finCongr ((Nat.add_comm n m).trans (h.trans (Nat.add_comm r s)))))
      (finProdBasis d.dualBasis c.dualBasis) (reversedDualProd e) *
        determinantScalar ((finProdBasis a b).reindex (finCongr h))
          (finProdBasis c d) e = (-1 : K) ^ (m * n + r * s) := by
  rw [determinantScalar_fin_reversedDualProd a b c d h e, mul_assoc,
    determinantScalar_fin_symm_mul (finProdBasis a b) (finProdBasis c d) h e, mul_one]

end DualDeterminants

section GenericHomotopy
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-- Base change preserves the actual chain square. -/
def genericTwoTermHom (f : TwoTermHom dP dQ) :
    TwoTermHom (dP.baseChange K) (dQ.baseChange K) where
  f0 := f.f0.baseChange K
  f1 := f.f1.baseChange K
  comm := by rw [← LinearMap.baseChange_comp, f.comm, LinearMap.baseChange_comp]

@[simp] theorem genericTwoTermHom_id (d : P0 →ₗ[R] P1) :
    genericTwoTermHom (K := K) (TwoTermHom.id d) =
      TwoTermHom.id (d.baseChange K) := by
  ext <;> simp [genericTwoTermHom]

@[simp] theorem genericTwoTermHom_comp (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS) :
    genericTwoTermHom (K := K) (g.comp f) =
      (genericTwoTermHom (K := K) g).comp (genericTwoTermHom (K := K) f) := by
  ext <;> simp [genericTwoTermHom, LinearMap.baseChange_comp]

/-- Base change retains both equations of a chain homotopy. -/
def genericTwoTermHomotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    TwoTermHomotopy (genericTwoTermHom (K := K) f) (genericTwoTermHom (K := K) g) where
  h := H.h.baseChange K
  h0 := by
    change f.f0.baseChange K - g.f0.baseChange K = H.h.baseChange K ∘ₗ dP.baseChange K
    rw [← LinearMap.baseChange_sub, H.h0, LinearMap.baseChange_comp]
  h1 := by
    change f.f1.baseChange K - g.f1.baseChange K = dQ.baseChange K ∘ₗ H.h.baseChange K
    rw [← LinearMap.baseChange_sub, H.h1, LinearMap.baseChange_comp]

def genericTwoTermHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    TwoTermHomotopyEquiv (dP.baseChange K) (dQ.baseChange K) where
  hom := genericTwoTermHom e.hom
  inv := genericTwoTermHom e.inv
  homInvId := by
    simpa only [genericTwoTermHom_comp, genericTwoTermHom_id] using
      genericTwoTermHomotopy (K := K) e.homInvId
  invHomId := by
    simpa only [genericTwoTermHom_comp, genericTwoTermHom_id] using
      genericTwoTermHomotopy (K := K) e.invHomId

variable [Module.Projective R P1] [Module.Projective R Q0] [Module.Projective R Q1]

theorem genericTwoTermHom_isQuasiIso (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    IsQuasiIso (genericTwoTermHom (K := K) f) := by
  have h := (genericTwoTermHomotopyEquiv (K := K)
    (projectiveQuasiIsoHomotopyEquiv f hf)).isQuasiIso
  simpa only [genericTwoTermHomotopyEquiv, projectiveQuasiIsoHomotopyEquiv_hom] using h

/-- The change in differential rank is exactly the change in the dimension
of degree zero. This follows from the actual generic H⁰ equivalence and
rank-nullity, not from an Euler characteristic hypothesis. -/
theorem genericDifferentialRank_quasiIso
    (p0 : IntegralDeterminantData R K P0) (q0 : IntegralDeterminantData R K Q0)
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    genericDifferentialRank (K := K) dP + q0.rank =
      genericDifferentialRank (K := K) dQ + p0.rank := by
  letI : Module.Finite K (K ⊗[R] P0) := Module.Finite.of_basis p0.basis
  letI : Module.Finite K (K ⊗[R] Q0) := Module.Finite.of_basis q0.basis
  have hk := (LinearEquiv.ofBijective (genericTwoTermHom (K := K) f).H0map
    (genericTwoTermHom_isQuasiIso f hf).1).finrank_eq
  have hp := (dP.baseChange K).finrank_range_add_finrank_ker
  have hq := (dQ.baseChange K).finrank_range_add_finrank_ker
  rw [Module.finrank_eq_card_basis p0.basis, Fintype.card_fin] at hp
  rw [Module.finrank_eq_card_basis q0.basis, Fintype.card_fin] at hq
  change Module.finrank K (LinearMap.ker (dP.baseChange K)) =
    Module.finrank K (LinearMap.ker (dQ.baseChange K)) at hk
  unfold genericDifferentialRank
  omega

end GenericHomotopy

section SignNormalization
variable {K : Type*} [Field K]

/-- The two cone-normalization signs and the two product-exchange signs
reduce to the sum of the actual differential ranks. -/
theorem dualCone_normalization_sign (p0 p1 q0 q1 rp rq : ℕ)
    (hEuler : p0 + q1 = q0 + p1) (hRank : rp + q0 = rq + p0) :
    (-1 : K) ^ (p0 * q1 + q0 * p1 + p1 * (q1 + 1) + q0 * (p0 + 1)) =
      (-1 : K) ^ (rp + rq) := by
  rw [neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (rp + rq)]
  congr 1
  have he := congrArg (fun n => n % 2) hEuler
  have hr := congrArg (fun n => n % 2) hRank
  dsimp only at he hr
  rw [Nat.add_mod p0 q1 2, Nat.add_mod q0 p1 2] at he
  rw [Nat.add_mod rp q0 2, Nat.add_mod rq p0 2] at hr
  rw [Nat.add_mod (p0 * q1 + q0 * p1 + p1 * (q1 + 1)) (q0 * (p0 + 1)) 2,
    Nat.add_mod (p0 * q1 + q0 * p1) (p1 * (q1 + 1)) 2,
    Nat.add_mod (p0 * q1) (q0 * p1) 2,
    Nat.mul_mod p0 q1 2, Nat.mul_mod q0 p1 2,
    Nat.mul_mod p1 (q1 + 1) 2, Nat.mul_mod q0 (p0 + 1) 2,
    Nat.add_mod q1 1 2, Nat.add_mod p0 1 2, Nat.add_mod rp rq 2]
  rcases Nat.mod_two_eq_zero_or_one p0 with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one p1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one q0 with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one q1 with h3 | h3 <;>
    simp only [h0, h1, h2, h3] at he hr ⊢ <;> omega

end SignNormalization

end ArithCoh.SerreLambda
