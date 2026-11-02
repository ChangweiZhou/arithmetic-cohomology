module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Composition of normalized integral determinant transport

The retained integral cone splittings satisfy an explicit stabilized identity.
After base change, ordered product bases compute its two block-exchange signs
and its canceled `-id` factor. These signs cancel against the normalization in
`integralTwoTermDeterminantTransport`, giving equality of the actual integral
tensor determinant-line maps for composition, without taking Picard classes.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda
open DRR
open scoped TensorProduct

section IntegralComposition
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-- The composite section is formed from the two supplied integral sections.
Its defining identity uses the actual chain-map square of `g`. -/
def compositeConeSection (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    IntegralConeSection (g.comp f) :=
  ⟨((LinearMap.fst R P1 Q0 ∘ₗ s.1 ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ t.1).prod
      ((g.f0 ∘ₗ LinearMap.snd R P1 Q0 ∘ₗ s.1 ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ t.1) +
        (LinearMap.snd R Q1 S0 ∘ₗ t.1))), by
    ext z
    have hs := LinearMap.congr_fun s.2 (t.1 z).1
    have ht := LinearMap.congr_fun t.2 z
    change f.f1 (s.1 (t.1 z).1).1 + dQ (s.1 (t.1 z).1).2 = (t.1 z).1 at hs
    change g.f1 (t.1 z).1 + dS (t.1 z).2 = z at ht
    change g.f1 (f.f1 (s.1 (t.1 z).1).1) +
      dS (g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2) = z
    rw [map_add, g.comm_apply, ← add_assoc, ← map_add, hs, ht]⟩

@[simp] theorem compositeConeSection_apply
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) (t : IntegralConeSection g) (z : S1) :
    (compositeConeSection f g s t).1 z =
      ((s.1 (t.1 z).1).1, g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2) := rfl

/-- Swap the last two factors, keeping the first factor and its order fixed. -/
def lastTwoSwap {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : ((A × B) × C) ≃ₗ[R] (A × C) × B :=
  (LinearEquiv.prodAssoc R A B C).trans
    (((LinearEquiv.refl R A).prodCongr (LinearEquiv.prodComm R B C)).trans
      (LinearEquiv.prodAssoc R A C B).symm)

@[simp] theorem lastTwoSwap_apply {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (a : A) (b : B) (c : C) :
    lastTwoSwap (R := R) ((a, b), c) = ((a, c), b) := rfl

/-- Sequential use of the two integral cone splittings on a stabilized cone. -/
def sequentialConeSplit (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    ((P0 × Q1) × S1) ≃ₗ[R] (S0 × P1) × Q1 :=
  ((orderedIntegralConeSplit f hf s).prodCongr (LinearEquiv.refl R S1)).trans
    (lastTwoSwap.trans
      (((orderedIntegralConeSplit g hg t).prodCongr (LinearEquiv.refl R P1)).trans
        lastTwoSwap))

/-- Add the first component of the second section to the extra input factor. -/
def compositionInputShear (g : TwoTermHom dQ dS) (t : IntegralConeSection g) : ((P0 × Q1) × S1) ≃ₗ[R] (P0 × Q1) × S1 :=
  upperShear ((0 : S1 →ₗ[R] P0).prod (LinearMap.fst R Q1 S0 ∘ₗ t.1))

/-- The output shear removes the redundant middle factor before cancellation. -/
def compositionOutputShear (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) : ((S0 × P1) × Q1) ≃ₗ[R] (S0 × P1) × Q1 :=
  ((LinearEquiv.prodComm R (S0 × P1) Q1).trans
    ((upperShear (-(f.f1 ∘ₗ LinearMap.snd R S0 P1))).trans
      (LinearEquiv.prodComm R Q1 (S0 × P1)))).trans
    (upperShear ((g.f0 ∘ₗ LinearMap.snd R P1 Q0 ∘ₗ s.1).prod
      (LinearMap.fst R P1 Q0 ∘ₗ s.1)))

/-- Removing the middle factor produces the composite cone, with precisely
`-id` on the canceled `Q¹` factor. This is the source of the composition sign. -/
theorem sequentialConeSplit_stabilized
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    ((compositionInputShear (P0 := P0) g t).trans
      (sequentialConeSplit f g hf hg s t)).trans (compositionOutputShear f g s) =
      lastTwoSwap.trans
        ((orderedIntegralConeSplit (g.comp f) (hg.comp hf)
          (compositeConeSection f g s t)).prodCongr (LinearEquiv.neg R)) := by
  apply LinearEquiv.ext
  rintro ⟨⟨p, q⟩, z⟩
  have hs := LinearMap.congr_fun s.2 (q + (t.1 z).1)
  change f.f1 (s.1 (q + (t.1 z).1)).1 +
    dQ (s.1 (q + (t.1 z).1)).2 = q + (t.1 z).1 at hs
  have hy : -(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 -
      f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1) = -q := by
    rw [dQ.map_add, f.f1.map_add, f.f1.map_neg, f.comm_apply]
    calc
      _ = -(f.f1 (s.1 (q + (t.1 z).1)).1 + dQ (s.1 (q + (t.1 z).1)).2) +
          (t.1 z).1 := by abel
      _ = -q := by rw [hs]; abel
  have hi : compositionInputShear (P0 := P0) g t ((p, q), z) =
      ((p, q + (t.1 z).1), z) := by
    ext <;> simp [compositionInputShear]
  simp only [LinearEquiv.trans_apply, hi]
  simp only [sub_eq_add_neg] at hy
  change
    (((g.f0 (f.f0 p + (s.1 (q + (t.1 z).1)).2) + (t.1 z).2) +
        g.f0 (s.1 (-(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
          -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1))).2,
      (-dP p + (s.1 (q + (t.1 z).1)).1) +
        (s.1 (-(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
          -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1))).1),
      -(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
        -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1)) =
    ((g.f0 (f.f0 p) + (g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2),
      -dP p + (s.1 (t.1 z).1).1), -q)
  rw [hy]
  simp only [map_add, map_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  ext <;> abel

end IntegralComposition

section GenericTripleProducts

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C D E F G H I : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
  [AddCommGroup I] [Module R I]

/-- Base change of a three-factor integral equivalence, keeping the ordered
product identifications used in the stabilized cone explicit. -/
def genericTripleEquiv (e : ((A × B) × C) ≃ₗ[R] (D × E) × F) :
    (((K ⊗[R] A) × (K ⊗[R] B)) × (K ⊗[R] C)) ≃ₗ[K]
      ((K ⊗[R] D) × (K ⊗[R] E)) × (K ⊗[R] F) :=
  ((TensorProduct.prodRight R K K A B).symm.prodCongr
    (LinearEquiv.refl K (K ⊗[R] C))).trans
      ((genericProdEquiv (K := K) e).trans
        ((TensorProduct.prodRight R K K D E).prodCongr
          (LinearEquiv.refl K (K ⊗[R] F))))

@[simp] theorem genericTripleEquiv_tmul
    (e : ((A × B) × C) ≃ₗ[R] (D × E) × F) (k : K) (a : A) (b : B) (c : C) :
    genericTripleEquiv (K := K) e ((k ⊗ₜ[R] a, k ⊗ₜ[R] b), k ⊗ₜ[R] c) =
      ((k ⊗ₜ[R] (e ((a, b), c)).1.1, k ⊗ₜ[R] (e ((a, b), c)).1.2),
        k ⊗ₜ[R] (e ((a, b), c)).2) := by
  simp [genericTripleEquiv, genericProdEquiv, baseChangeEquiv]

theorem genericTripleEquiv_trans
    (e : ((A × B) × C) ≃ₗ[R] (D × E) × F)
    (e' : ((D × E) × F) ≃ₗ[R] (G × H) × I) :
    genericTripleEquiv (K := K) (e.trans e') =
      (genericTripleEquiv (K := K) e).trans (genericTripleEquiv (K := K) e') := by
  unfold genericTripleEquiv
  rw [genericProdEquiv_trans]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]

theorem genericTripleEquiv_prodCongr
    (e : (A × B) ≃ₗ[R] D × E) (e' : C ≃ₗ[R] F) :
    genericTripleEquiv (K := K) (e.prodCongr e') =
      (genericProdEquiv (K := K) e).prodCongr (baseChangeEquiv (K := K) e') := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [baseChangeEquiv] using
        genericTripleEquiv_tmul (K := K) (e.prodCongr e') k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [baseChangeEquiv] using
        genericTripleEquiv_tmul (K := K) (e.prodCongr e') k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [baseChangeEquiv, ← Prod.zero_eq_mk] using
      genericTripleEquiv_tmul (K := K) (e.prodCongr e') k (0 : A) (0 : B) c

theorem genericTripleEquiv_lastTwoSwap :
    genericTripleEquiv (K := K) (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) =
      lastTwoSwap (R := K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa using genericTripleEquiv_tmul (K := K)
        (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa using genericTripleEquiv_tmul (K := K)
        (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa using genericTripleEquiv_tmul (K := K)
      (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k (0 : A) (0 : B) c

theorem genericTripleEquiv_upperShear (u : C →ₗ[R] A × B) :
    genericTripleEquiv (K := K) (upperShear u) =
      upperShear ((TensorProduct.prodRight R K K A B).toLinearMap ∘ₗ u.baseChange K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [upperShear_apply] using
        genericTripleEquiv_tmul (K := K) (upperShear u) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [upperShear_apply] using
        genericTripleEquiv_tmul (K := K) (upperShear u) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [upperShear_apply] using
      genericTripleEquiv_tmul (K := K) (upperShear u) k (0 : A) (0 : B) c

theorem genericTripleEquiv_lowerShear (u : (A × B) →ₗ[R] C) :
    genericTripleEquiv (K := K)
      ((LinearEquiv.prodComm R (A × B) C).trans
        ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) =
      lowerShear ((u.baseChange K) ∘ₗ (TensorProduct.prodRight R K K A B).symm.toLinearMap) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [lowerShear_apply, upperShear_apply] using genericTripleEquiv_tmul (K := K)
        ((LinearEquiv.prodComm R (A × B) C).trans
          ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [lowerShear_apply, upperShear_apply] using genericTripleEquiv_tmul (K := K)
        ((LinearEquiv.prodComm R (A × B) C).trans
          ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [lowerShear_apply, upperShear_apply, ← Prod.zero_eq_mk] using genericTripleEquiv_tmul (K := K)
      ((LinearEquiv.prodComm R (A × B) C).trans
        ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k (0 : A) (0 : B) c

@[simp] theorem baseChangeEquiv_refl :
    baseChangeEquiv (K := K) (LinearEquiv.refl R A) = LinearEquiv.refl K (K ⊗[R] A) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro k a
  simp [baseChangeEquiv]

@[simp] theorem baseChangeEquiv_neg :
    baseChangeEquiv (K := K) (LinearEquiv.neg R : A ≃ₗ[R] A) =
      LinearEquiv.neg K := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro k a
  simp [baseChangeEquiv, TensorProduct.tmul_neg]

end GenericTripleProducts

section FiniteDeterminantCoordinates

variable {K A B C D E : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinate determinant of a direct sum is the product of the two
coordinate determinants, with the same order on both sides. -/
theorem determinantScalar_prod
    (a : Module.Basis ι K A) (b : Module.Basis κ K B)
    (c : Module.Basis ι K C) (d : Module.Basis κ K D)
    (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    determinantScalar (a.prod b) (c.prod d) (e.prodCongr f) =
      determinantScalar a c e * determinantScalar b d f := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (c.prod d).toMatrix (fun i => (e.prodCongr f) (a.prod b i)) =
      Matrix.fromBlocks (c.toMatrix (fun i => e (a i))) 0 0
        (d.toMatrix (fun i => f (b i))) := by
    ext (i | i) (j | j) <;> simp [Module.Basis.toMatrix_apply]
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

/-- Finite ordered coordinate determinants compose without any unrecorded
choice of an index permutation. -/
theorem determinantScalar_fin_trans {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (hmn : m = n) (hnr : n = r)
    (e : A ≃ₗ[K] B) (f : B ≃ₗ[K] C) :
    determinantScalar (a.reindex (finCongr (hmn.trans hnr))) c (e.trans f) =
      determinantScalar (b.reindex (finCongr hnr)) c f *
        determinantScalar (a.reindex (finCongr hmn)) b e := by
  subst n r
  simpa only [finCongr_refl, Module.Basis.reindex_refl] using
    determinantScalar_trans a b c e f

/-- Ordered concatenation is compatible with the direct-sum product formula. -/
theorem determinantScalar_fin_prod {m n r s : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) (d : Module.Basis (Fin s) K D)
    (hmr : m = r) (hns : n = s) (e : A ≃ₗ[K] C) (f : B ≃ₗ[K] D) :
    determinantScalar ((finProdBasis a b).reindex (finCongr (congrArg₂ (· + ·) hmr hns)))
      (finProdBasis c d) (e.prodCongr f) =
      determinantScalar (a.reindex (finCongr hmr)) c e *
        determinantScalar (b.reindex (finCongr hns)) d f := by
  subst r s
  simp only [finCongr_refl, Module.Basis.reindex_refl, finProdBasis,
    determinantScalar_reindex, determinantScalar_prod]

@[simp] theorem finProdBasis_castAdd {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) (i : Fin m) :
    finProdBasis a b (Fin.castAdd n i) = (a i, 0) := by
  simp [finProdBasis]

@[simp] theorem finProdBasis_natAdd {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) (i : Fin n) :
    finProdBasis a b (Fin.natAdd m i) = (0, b i) := by
  simp [finProdBasis]

/-- Reassociation preserves the concatenated order of the three bases. -/
theorem finProdBasis_assoc {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    (((finProdBasis (finProdBasis a b) c).reindex (finCongr (Nat.add_assoc m n r))).map
      (LinearEquiv.prodAssoc K A B C)) = finProdBasis a (finProdBasis b c) := by
  apply DFunLike.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hj : (finCongr (Nat.add_assoc m n r)).symm (Fin.castAdd (n + r) j) =
        Fin.castAdd r (Fin.castAdd n j) := by apply Fin.ext; rfl
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hj]
    simp
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      have hk : (finCongr (Nat.add_assoc m n r)).symm
          (Fin.natAdd m (Fin.castAdd r k)) = Fin.castAdd r (Fin.natAdd m k) := by
        apply Fin.ext; rfl
      rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hk]
      simp
    · intro k
      have hk : (finCongr (Nat.add_assoc m n r)).symm
          (Fin.natAdd m (Fin.natAdd n k)) = Fin.natAdd (m + n) k := by
        apply Fin.ext
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hk]
      simp

/-- Reassociation contributes scalar one, with the rank equality explicit. -/
theorem determinantScalar_fin_assoc {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis (finProdBasis a b) c).reindex (finCongr (Nat.add_assoc m n r)))
      (finProdBasis a (finProdBasis b c)) (LinearEquiv.prodAssoc K A B C) = 1 := by
  rw [← finProdBasis_assoc a b c]
  exact determinantScalar_map_basis _ _

/-- The sign of the actual ordered block exchange, including its `Fin` cast. -/
theorem sign_finAddFlip_cast (m n : ℕ) :
    Equiv.Perm.sign ((finAddFlip : Fin (m + n) ≃ Fin (n + m)).trans
      (finCongr (Nat.add_comm n m))) = (-1 : ℤˣ) ^ (m * n) := by
  classical
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  dsimp [finAddFlip]
  simp only [Fin.cast_lt_cast]
  simp_rw [← finSumFinEquiv.prod_comp, ← Finset.prod_map_equiv finSumFinEquiv.symm]
  simp only [Equiv.symm_apply_apply, ← Fin.val_fin_lt, Equiv.symm_symm,
    Function.comp_apply, ← Finset.prod_ite_mem_eq (Finset.map _ _),
    Finset.mem_map_equiv, Finset.mem_Ioi, Fintype.prod_sum_type,
    finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.swap_inl,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.swap_inr,
    add_lt_add_iff_left, ← ite_not (α := ℤˣ) (p := _ < _) (y := 1),
    ← ite_and, and_not_self]
  simp [(Fin.isLt _).trans_le, (Fin.isLt _).le.trans, ← pow_mul, Nat.mul_comm]

/-- Exchanging two ordered blocks has exactly the Koszul determinant sign. -/
theorem determinantScalar_finProdBasis_prodComm {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B) :
    determinantScalar
      ((finProdBasis a b).reindex (finCongr (Nat.add_comm m n)))
      (finProdBasis b a) (LinearEquiv.prodComm K A B) =
      (-1 : K) ^ (m * n) := by
  classical
  let σ : Equiv.Perm (Fin (n + m)) :=
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans
      (finCongr (Nat.add_comm m n))
  have hb (j : Fin (n + m)) :
      LinearEquiv.prodComm K A B
        (((finProdBasis a b).reindex (finCongr (Nat.add_comm m n))) (σ j)) =
        finProdBasis b a j := by
    simp only [σ, Equiv.trans_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    induction j using Fin.addCases <;>
      simp [finProdBasis, Module.Basis.reindex_apply]
  have hv :
      (fun i => LinearEquiv.prodComm K A B
        (((finProdBasis a b).reindex (finCongr (Nat.add_comm m n))) i)) =
      (finProdBasis b a : Fin (n + m) → B × A) ∘ σ.symm := by
    funext i
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using hb (σ.symm i)
  unfold determinantScalar
  rw [hv, AlternatingMap.map_perm, Module.Basis.det_self, Equiv.Perm.sign_symm]
  rw [show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (n * m) from sign_finAddFlip_cast n m]
  simp [Units.smul_def, zsmul_eq_mul, Nat.mul_comm]

theorem determinantScalar_fin_symm_mul {m n : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (h : m = n) (e : A ≃ₗ[K] B) :
    determinantScalar (b.reindex (finCongr h.symm)) a e.symm *
      determinantScalar (a.reindex (finCongr h)) b e = 1 := by
  subst n
  simpa only [finCongr_refl, Module.Basis.reindex_refl] using
    determinantScalar_symm_mul a b e

theorem determinantScalar_fin_assoc_symm {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis a (finProdBasis b c)).reindex
        (finCongr (Nat.add_assoc m n r).symm))
      (finProdBasis (finProdBasis a b) c)
      (LinearEquiv.prodAssoc K A B C).symm = 1 := by
  have h := determinantScalar_fin_symm_mul
    (finProdBasis (finProdBasis a b) c) (finProdBasis a (finProdBasis b c))
    (Nat.add_assoc m n r) (LinearEquiv.prodAssoc K A B C)
  rw [determinantScalar_fin_assoc, mul_one] at h
  exact h

/-- The stabilized cone exchanges only its last two ordered factors. -/
theorem determinantScalar_fin_lastTwoSwap {m n r : ℕ}
    (a : Module.Basis (Fin m) K A) (b : Module.Basis (Fin n) K B)
    (c : Module.Basis (Fin r) K C) :
    determinantScalar
      ((finProdBasis (finProdBasis a b) c).reindex
        (finCongr (Nat.add_right_comm m n r)))
      (finProdBasis (finProdBasis a c) b)
      (lastTwoSwap (R := K) (A := A) (B := B) (C := C)) =
      (-1 : K) ^ (n * r) := by
  rw [lastTwoSwap,
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis a b) c)
      (finProdBasis a (finProdBasis b c))
      (finProdBasis (finProdBasis a c) b)
      (Nat.add_assoc m n r)
      ((congrArg (m + ·) (Nat.add_comm n r)).trans
        (Nat.add_assoc m r n).symm),
    determinantScalar_fin_trans
      (finProdBasis a (finProdBasis b c))
      (finProdBasis a (finProdBasis c b))
      (finProdBasis (finProdBasis a c) b)
      (congrArg (m + ·) (Nat.add_comm n r))
      (Nat.add_assoc m r n).symm]
  rw [determinantScalar_fin_assoc, determinantScalar_fin_assoc_symm,
    determinantScalar_fin_prod a (finProdBasis b c) a (finProdBasis c b)
      rfl (Nat.add_comm n r),
    determinantScalar_finProdBasis_prodComm]
  simp

/-- The canceled middle factor contributes one minus sign per basis vector. -/
theorem determinantScalar_neg {n : ℕ} (a : Module.Basis (Fin n) K A) :
    determinantScalar a a (LinearEquiv.neg K) = (-1 : K) ^ n := by
  change a.det (fun i => -a i) = _
  have h := a.det.toMultilinearMap.map_smul_univ (fun _ => (-1 : K)) a
  change a.det (fun i => (-1 : K) • a i) =
    (∏ _ : Fin n, (-1 : K)) • a.det a at h
  simpa only [neg_one_smul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.Basis.det_self, mul_one] using h

end FiniteDeterminantCoordinates

section ConeCompositionScalars

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
  (s0 : IntegralDeterminantData R K S0) (s1 : IntegralDeterminantData R K S1)

include q0 in
/-- Rank equality for the stabilized comparison follows from the two actual
integral cone equivalences. -/
theorem compositionRankEquality
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    (p0.rank + q1.rank) + s1.rank = (s0.rank + p1.rank) + q1.rank := by
  have h₁ := coneRankEquality p0 p1 q0 q1 f hf s
  have h₂ := coneRankEquality q0 q1 s0 s1 g hg t
  omega

/-- The sequential splitting retains both block-exchange signs, as well as
the actual coordinate scalars of the two integral splittings. -/
theorem sequentialConeSplit_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    determinantScalar
      ((finProdBasis (finProdBasis p0.basis q1.basis) s1.basis).reindex
        (finCongr (compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t)))
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K) (sequentialConeSplit f g hf hg s t)) =
      (-1 : K) ^ (q1.rank * p1.rank) * integralConeScalar q0 q1 s0 s1 g hg t *
        (-1 : K) ^ (p1.rank * s1.rank) * integralConeScalar p0 p1 q0 q1 f hf s := by
  simp only [sequentialConeSplit, genericTripleEquiv_trans,
    genericTripleEquiv_prodCongr, genericTripleEquiv_lastTwoSwap, baseChangeEquiv_refl]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
    (finProdBasis (finProdBasis q0.basis p1.basis) s1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (congrArg (· + s1.rank) (coneRankEquality p0 p1 q0 q1 f hf s))
    (by have h := coneRankEquality q0 q1 s0 s1 g hg t; omega)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis q0.basis p1.basis) s1.basis)
    (finProdBasis (finProdBasis q0.basis s1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (Nat.add_right_comm q0.rank p1.rank s1.rank)
    (by have h := coneRankEquality q0 q1 s0 s1 g hg t; omega)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis q0.basis s1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis q1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (congrArg (· + p1.rank) (coneRankEquality q0 q1 s0 s1 g hg t))
    (Nat.add_right_comm s0.rank q1.rank p1.rank)]
  rw [determinantScalar_fin_prod
      (finProdBasis p0.basis q1.basis) s1.basis
      (finProdBasis q0.basis p1.basis) s1.basis
      (coneRankEquality p0 p1 q0 q1 f hf s) rfl,
    determinantScalar_fin_prod
      (finProdBasis q0.basis s1.basis) p1.basis
      (finProdBasis s0.basis q1.basis) p1.basis
      (coneRankEquality q0 q1 s0 s1 g hg t) rfl,
    determinantScalar_fin_lastTwoSwap, determinantScalar_fin_lastTwoSwap]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_refl, mul_one]
  rfl

/-- The composite side of the stabilized identity has precisely the sign of
minus the identity on the canceled middle factor. -/
theorem stabilizedCompositeConeSplit_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    determinantScalar
      ((finProdBasis (finProdBasis p0.basis q1.basis) s1.basis).reindex
        (finCongr (compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t)))
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K)
        (lastTwoSwap.trans
          ((orderedIntegralConeSplit (g.comp f) (hg.comp hf)
            (compositeConeSection f g s t)).prodCongr (LinearEquiv.neg R)))) =
      integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
        (compositeConeSection f g s t) * (-1 : K) ^ q1.rank *
          (-1 : K) ^ (q1.rank * s1.rank) := by
  simp only [genericTripleEquiv_trans, genericTripleEquiv_prodCongr,
    genericTripleEquiv_lastTwoSwap, baseChangeEquiv_neg]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
    (finProdBasis (finProdBasis p0.basis s1.basis) q1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (Nat.add_right_comm p0.rank q1.rank s1.rank)
    (congrArg (· + q1.rank)
      (coneRankEquality p0 p1 s0 s1 (g.comp f) (hg.comp hf) (compositeConeSection f g s t))),
    determinantScalar_fin_prod
      (finProdBasis p0.basis s1.basis) q1.basis
      (finProdBasis s0.basis p1.basis) q1.basis
      (coneRankEquality p0 p1 s0 s1 (g.comp f) (hg.comp hf) (compositeConeSection f g s t)) rfl,
    determinantScalar_fin_lastTwoSwap]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_neg]
  rfl

/-- The input correction is the base change of an integral upper shear. -/
theorem compositionInputShear_scalar
    (g : TwoTermHom dQ dS) (t : IntegralConeSection g) :
    determinantScalar (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
      (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
      (genericTripleEquiv (K := K) (compositionInputShear (P0 := P0) g t)) = 1 := by
  rw [compositionInputShear, genericTripleEquiv_upperShear, finProdBasis,
    determinantScalar_reindex, determinantScalar_upperShear]

/-- Both output corrections are integral shears, hence have scalar one. -/
theorem compositionOutputShear_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS) (s : IntegralConeSection f) :
    determinantScalar (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K) (compositionOutputShear f g s)) = 1 := by
  rw [compositionOutputShear, genericTripleEquiv_trans,
    genericTripleEquiv_lowerShear, genericTripleEquiv_upperShear,
    determinantScalar_trans _ (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)]
  simp only [finProdBasis, determinantScalar_reindex,
    determinantScalar_lowerShear, determinantScalar_upperShear, one_mul]

/-- The exact raw composition identity is obtained by taking determinants of
the retained integral stabilization, including its canceled negative factor. -/
theorem integralConeScalar_comp_signed
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
        (compositeConeSection f g s t) * (-1 : K) ^ (q1.rank * (s1.rank + 1)) =
      (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s) *
        (-1 : K) ^ (p1.rank * (s1.rank + q1.rank)) := by
  let a := finProdBasis (finProdBasis p0.basis q1.basis) s1.basis
  let b := finProdBasis (finProdBasis s0.basis p1.basis) q1.basis
  let h := compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t
  have he := congrArg
    (fun e => determinantScalar (a.reindex (finCongr h)) b (genericTripleEquiv (K := K) e))
    (sequentialConeSplit_stabilized f g hf hg s t)
  dsimp only at he
  rw [genericTripleEquiv_trans, genericTripleEquiv_trans,
    determinantScalar_fin_trans a b b h rfl,
    determinantScalar_fin_trans a a b rfl h] at he
  simp only [finCongr_refl, Module.Basis.reindex_refl] at he
  dsimp only [a, b, h] at he
  rw [compositionOutputShear_scalar, compositionInputShear_scalar, one_mul, mul_one,
    sequentialConeSplit_scalar p0 p1 q0 q1 s0 s1 f g hf hg s t,
    stabilizedCompositeConeSplit_scalar p0 p1 q0 q1 s0 s1 f g hf hg s t] at he
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [Nat.mul_comm q1.rank p1.rank, mul_assoc, mul_comm, mul_left_comm] using he.symm

/-- The existing graded correction cancels exactly the signs in the genuine
integral stabilization. No new normalization scalar is chosen here. -/
theorem integralConeScalar_normalized_comp
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g)
    (u : IntegralConeSection (g.comp f)) :
    (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
        integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf) u =
      ((-1 : K) ^ (q1.rank * (s1.rank + 1)) * integralConeScalar q0 q1 s0 s1 g hg t) *
        ((-1 : K) ^ (p1.rank * (q1.rank + 1)) * integralConeScalar p0 p1 q0 q1 f hf s) := by
  rw [integralConeScalar_section_independent p0 p1 s0 s1 (g.comp f) (hg.comp hf)
    (compositeConeSection f g s t) u]
  have he := integralConeScalar_comp_signed p0 p1 q0 q1 s0 s1 f g hf hg s t
  have hparity : (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
      (-1 : K) ^ (p1.rank * (s1.rank + q1.rank)) =
        (-1 : K) ^ (p1.rank * (q1.rank + 1)) := by
    rw [← pow_add]
    have hn : p1.rank * (s1.rank + 1) + p1.rank * (s1.rank + q1.rank) =
        p1.rank * (q1.rank + 1) + 2 * (p1.rank * s1.rank) := by ring
    rw [hn, pow_add, pow_mul (-1 : K) 2 (p1.rank * s1.rank)]
    simp
  have hsquare : (-1 : K) ^ (q1.rank * (s1.rank + 1)) *
      (-1 : K) ^ (q1.rank * (s1.rank + 1)) = 1 := by
    rw [← mul_pow]
    simp
  apply mul_right_cancel₀ (pow_ne_zero (q1.rank * (s1.rank + 1)) (neg_ne_zero.mpr one_ne_zero))
  calc
    _ = (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
        (integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
          (compositeConeSection f g s t) * (-1 : K) ^ (q1.rank * (s1.rank + 1))) := by ring
    _ = (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s) *
        ((-1 : K) ^ (p1.rank * (s1.rank + 1)) *
          (-1 : K) ^ (p1.rank * (s1.rank + q1.rank))) := by rw [he]; ring
    _ = _ := by
      rw [hparity]
      calc
        _ = ((-1 : K) ^ (q1.rank * (s1.rank + 1)) *
            (-1 : K) ^ (q1.rank * (s1.rank + 1))) *
            (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s *
              (-1 : K) ^ (p1.rank * (q1.rank + 1))) := by rw [hsquare, one_mul]
        _ = _ := by ring

end ConeCompositionScalars

section ScalarComposition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Once the coordinate scalars have been computed, their composition is an
actual equality of the tensor determinant-line maps. This lemma retains all
integral lattice relations and does not pass to isomorphism classes. -/
theorem lambdaTransportFromScalar_trans
    (I0 I1 J0 J1 L0 L1 : (Submodule R K)ˣ)
    (c d : K) (hc : c ≠ 0) (hd : d ≠ 0)
    (hIJ : (J0 : Submodule R K) * I1 =
      Submodule.span R {c} * ((I0 : Submodule R K) * J1))
    (hJL : (L0 : Submodule R K) * J1 =
      Submodule.span R {d} * ((J0 : Submodule R K) * L1))
    (hIL : (L0 : Submodule R K) * I1 =
      Submodule.span R {d * c} * ((I0 : Submodule R K) * L1)) :
    lambdaTransportFromScalar I0 I1 L0 L1 (d * c) (mul_ne_zero hd hc) hIL =
      (lambdaTransportFromScalar I0 I1 J0 J1 c hc hIJ).trans
        (lambdaTransportFromScalar J0 J1 L0 L1 d hd hJL) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv L0 L1).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv L0 L1
    (lambdaTransportFromScalar I0 I1 L0 L1 (d * c) (mul_ne_zero hd hc) hIL x) : K) =
    (lambdaLatticeEquiv L0 L1
      (lambdaTransportFromScalar J0 J1 L0 L1 d hd hJL
        (lambdaTransportFromScalar I0 I1 J0 J1 c hc hIJ x)) : K)
  rw [lambdaTransportFromScalar_coordinate, lambdaTransportFromScalar_coordinate,
    lambdaTransportFromScalar_coordinate, mul_assoc]

end ScalarComposition
section NormalizedCoordinates

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The normalized transport acts in the retained lattice coordinates by the
actual cone scalar with the explicit graded correction. -/
theorem integralTwoTermDeterminantTransport_coordinate
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)
    (x : LambdaLine p0.lattice p1.lattice) :
    (lambdaLatticeEquiv q0.lattice q1.lattice
      (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s x) : K) =
      ((-1 : K) ^ (p1.rank * (q1.rank + 1)) *
        integralConeScalar p0 p1 q0 q1 f hf s) *
          (lambdaLatticeEquiv p0.lattice p1.lattice x : K) := by
  change (lambdaLatticeEquiv q0.lattice q1.lattice
    (((-1 : R) ^ (p1.rank * (q1.rank + 1))) •
      (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
        (integralConeScalar p0 p1 q0 q1 f hf s) _ _ x)) : K) = _
  rw [map_smul]
  change (((-1 : R) ^ (p1.rank * (q1.rank + 1))) •
    (lambdaLatticeEquiv q0.lattice q1.lattice
      (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
        (integralConeScalar p0 p1 q0 q1 f hf s) _ _ x) : K)) = _
  rw [Algebra.smul_def, map_pow, map_neg, map_one,
    lambdaTransportFromScalar_coordinate, mul_assoc]

end NormalizedCoordinates
section TransportComposition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
  (s0 : IntegralDeterminantData R K S0) (s1 : IntegralDeterminantData R K S1)

/-- Genuine quasi-isomorphisms compose as actual normalized integral maps of
tensor determinant lines, independently of all three integral sections. -/
theorem integralTwoTermDeterminantTransport_comp
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g)
    (u : IntegralConeSection (g.comp f)) :
    integralTwoTermDeterminantTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) u =
      (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).trans
        (integralTwoTermDeterminantTransport q0 q1 s0 s1 g hg t) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv s0.lattice s1.lattice).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv s0.lattice s1.lattice
    (integralTwoTermDeterminantTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) u x) : K) =
    (lambdaLatticeEquiv s0.lattice s1.lattice
      (integralTwoTermDeterminantTransport q0 q1 s0 s1 g hg t
        (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s x)) : K)
  rw [integralTwoTermDeterminantTransport_coordinate,
    integralTwoTermDeterminantTransport_coordinate,
    integralTwoTermDeterminantTransport_coordinate,
    integralConeScalar_normalized_comp p0 p1 q0 q1 s0 s1 f g hf hg s t u, mul_assoc]

/-- Section-free projective transport is functorial on actual quasi-isomorphisms. -/
theorem twoTermDetTransport_comp [Module.Projective R Q1] [Module.Projective R S1]
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) :
    twoTermDetTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) =
      (twoTermDetTransport p0 p1 q0 q1 f hf).trans
        (twoTermDetTransport q0 q1 s0 s1 g hg) :=
  integralTwoTermDeterminantTransport_comp p0 p1 q0 q1 s0 s1 f g hf hg
    (chooseIntegralConeSection f hf) (chooseIntegralConeSection g hg)
    (chooseIntegralConeSection (g.comp f) (hg.comp hf))

/-- The chosen integral splitting does not affect identity normalization. -/
theorem twoTermDetTransport_id [Module.Projective R P1] (d : P0 →ₗ[R] P1) :
    twoTermDetTransport p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) =
      LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) :=
  integralTwoTermDeterminantTransport_id p0 p1 d _

/-- Homotopic comparison maps give equal section-free integral line maps. -/
theorem twoTermDetTransport_homotopy [Module.Projective R Q1]
    {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) :
    twoTermDetTransport p0 p1 q0 q1 g hg = twoTermDetTransport p0 p1 q0 q1 f hf :=
  integralTwoTermDeterminantTransport_homotopy p0 p1 q0 q1 H hf hg _ _

end TransportComposition
end ArithCoh.SerreLambda
