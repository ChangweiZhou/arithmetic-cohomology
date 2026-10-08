module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport

/-!
# Actual determinant maps of integral short exact rows

The maps are constructed from the injection, quotient and an integral section.
Projectivity of the quotient produces that section. Its change is an upper
shear, so the determinant map is independent of the section. All lattice
equalities precede passage to Picard classes.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps

open SerreLambda

section Rows

variable {R : Type*} [CommRing R]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The actual maps and exactness of a short exact row. -/
structure ExactRow (R : Type*) [CommRing R] (A B C : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] where
  i : A →ₗ[R] B
  q : B →ₗ[R] C
  injective : Function.Injective i
  surjective : Function.Surjective q
  exact : Function.Exact i q

namespace ExactRow

variable (E : ExactRow R A B C)

abbrev Section := { s : C →ₗ[R] B // E.q ∘ₗ s = LinearMap.id }

/-- This is a section over the integral ring, not just over its fraction field. -/
def chooseSection [Module.Projective R C] : E.Section :=
  ⟨Classical.choose (Module.projective_lifting_property E.q LinearMap.id E.surjective),
    Classical.choose_spec (Module.projective_lifting_property E.q LinearMap.id E.surjective)⟩

def split (s : E.Section) : (A × C) ≃ₗ[R] B :=
  ((E.exact.splitSurjectiveEquiv E.injective) s).1.symm

@[simp] theorem split_apply (s : E.Section) (a : A) (c : C) :
    E.split s (a, c) = E.i a + s.1 c := rfl

@[simp] theorem quotient_split (s : E.Section) (z : A × C) :
    E.q (E.split s z) = z.2 := by
  change E.q (E.i z.1 + s.1 z.2) = z.2
  rw [map_add, E.exact.apply_apply_eq_zero, zero_add]
  exact LinearMap.congr_fun s.2 z.2

@[simp] theorem split_symm_snd (s : E.Section) (b : B) :
    ((E.split s).symm b).2 = E.q b := by
  rw [← E.quotient_split s, LinearEquiv.apply_symm_apply]

def sectionChange (s t : E.Section) : C →ₗ[R] A :=
  LinearMap.fst R A C ∘ₗ (E.split s).symm.toLinearMap ∘ₗ t.1

theorem split_change (s t : E.Section) :
    E.split t = (upperShear (E.sectionChange s t)).trans (E.split s) := by
  apply LinearEquiv.ext
  rintro ⟨a, c⟩
  have ht : E.q (t.1 c) = c := LinearMap.congr_fun t.2 c
  have he : E.split s (E.sectionChange s t c, c) = t.1 c := by
    have hpair : (E.sectionChange s t c, c) = (E.split s).symm (t.1 c) := by
      apply Prod.ext
      · rfl
      · rw [E.split_symm_snd, ht]
    rw [hpair, LinearEquiv.apply_symm_apply]
  change E.i (E.sectionChange s t c) + s.1 c = t.1 c at he
  change E.i a + t.1 c = E.i (a + E.sectionChange s t c) + s.1 c
  rw [map_add, add_assoc, he]

end ExactRow
end Rows

section Generic

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The retained integral splitting after the canonical product/base-change
identification. -/
def genericRowSplit (e : (A × C) ≃ₗ[R] B) :
    ((K ⊗[R] A) × (K ⊗[R] C)) ≃ₗ[K] K ⊗[R] B :=
  (TensorProduct.prodRight R K K A C).symm.trans (baseChangeEquiv (K := K) e)

@[simp] theorem genericRowSplit_tmul (e : (A × C) ≃ₗ[R] B)
    (k : K) (a : A) (c : C) :
    genericRowSplit (K := K) e (k ⊗ₜ[R] a, k ⊗ₜ[R] c) = k ⊗ₜ[R] e (a,c) := by
  simp [genericRowSplit, baseChangeEquiv]

theorem genericRowSplit_precomp (e : (A × C) ≃ₗ[R] B)
    (u : (A × C) ≃ₗ[R] A × C) :
    genericRowSplit (K := K) (u.trans e) =
      (genericProdEquiv (K := K) u).trans (genericRowSplit (K := K) e) := by
  have hbc : baseChangeEquiv (K := K) (u.trans e) =
      (baseChangeEquiv (K := K) u).trans (baseChangeEquiv (K := K) e) :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) u e
  unfold genericRowSplit genericProdEquiv
  rw [hbc]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem genericRowSplit_lattices (e : (A × C) ≃ₗ[R] B) :
    ((canLattice R K A).prod (canLattice R K C)).map
      ((genericRowSplit (K := K) e).toLinearMap.restrictScalars R) =
        canLattice R K B := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩, ⟨⟨a,ha⟩,⟨c,hc⟩⟩,h⟩
    change 1 ⊗ₜ[R] a = x at ha
    change 1 ⊗ₜ[R] c = y at hc
    subst x y
    change genericRowSplit (K := K) e (1 ⊗ₜ[R] a, 1 ⊗ₜ[R] c) = z at h
    exact ⟨e (a,c), by simpa only [genericRowSplit_tmul] using h⟩
  · rintro ⟨b,hb⟩
    change 1 ⊗ₜ[R] b = z at hb
    subst z
    refine ⟨(1 ⊗ₜ[R] (e.symm b).1, 1 ⊗ₜ[R] (e.symm b).2),
      ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩, ?_⟩
    change genericRowSplit (K := K) e
      (1 ⊗ₜ[R] (e.symm b).1, 1 ⊗ₜ[R] (e.symm b).2) = 1 ⊗ₜ[R] b
    rw [genericRowSplit_tmul, Prod.mk.eta, LinearEquiv.apply_symm_apply]

variable (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
  (c : IntegralDeterminantData R K C) (E : ExactRow R A B C)

theorem rowRankEquality (s : E.Section) : a.rank + c.rank = b.rank := by
  have h := Fintype.card_congr ((finProdBasis a.basis c.basis).indexEquiv
    (b.basis.map (genericRowSplit (K := K) (E.split s)).symm))
  simpa using h

/-- The determinant of the genuine splitting in the supplied generic bases. -/
def rowScalar (s : E.Section) : K :=
  determinantScalar
    ((finProdBasis a.basis c.basis).reindex (finCongr (rowRankEquality a b c E s)))
    b.basis (genericRowSplit (K := K) (E.split s))

theorem rowScalar_ne_zero (s : E.Section) : rowScalar a b c E s ≠ 0 :=
  determinantScalar_ne_zero _ _ _

theorem rowScalar_section_independent (s t : E.Section) :
    rowScalar a b c E t = rowScalar a b c E s := by
  let basis := (finProdBasis a.basis c.basis).reindex
    (finCongr (rowRankEquality a b c E s))
  change determinantScalar basis b.basis (genericRowSplit (K := K) (E.split t)) =
    determinantScalar basis b.basis (genericRowSplit (K := K) (E.split s))
  rw [E.split_change s t, genericRowSplit_precomp, genericProdEquiv_upperShear,
    determinantScalar_trans basis basis]
  have hs : determinantScalar basis basis
      (upperShear ((E.sectionChange s t).baseChange K)) = 1 := by
    rw [determinantScalar_reindex, finProdBasis, determinantScalar_reindex,
      determinantScalar_upperShear]
  rw [hs, mul_one]

theorem rowScalar_lattices (s : E.Section) :
    (b.lattice : Submodule R K) = Submodule.span R {rowScalar a b c E s} *
      ((a.lattice : Submodule R K) * c.lattice) := by
  have h := detIdeal_map_normalized
    ((finProdBasis a.basis c.basis).reindex (finCongr (rowRankEquality a b c E s)))
    b.basis (genericRowSplit (K := K) (E.split s))
    ((canLattice R K A).prod (canLattice R K C))
  rw [genericRowSplit_lattices] at h
  simpa only [rowScalar, finProdBasis, detIdeal_reindex, detIdeal_prod,
    ← a.lattice_eq, ← b.lattice_eq, ← c.lattice_eq] using h

variable [FaithfulSMul R K]

/-- Actual determinant modules, not their classes. -/
def rowDeterminantMap (s : E.Section) :
    (a.lattice ⊗[R] c.lattice) ≃ₗ[R] b.lattice :=
  (Submodule.tensorEquivMul a.lattice c.lattice).trans
    (scalarLatticeEquiv (rowScalar a b c E s) (rowScalar_ne_zero a b c E s) _ _
      (rowScalar_lattices a b c E s))

@[simp] theorem rowDeterminantMap_coordinate (s : E.Section)
    (x : a.lattice ⊗[R] c.lattice) :
    (rowDeterminantMap a b c E s x : K) =
      rowScalar a b c E s * (Submodule.tensorEquivMul a.lattice c.lattice x : K) := rfl

theorem rowDeterminantMap_section_independent (s t : E.Section) :
    rowDeterminantMap a b c E t = rowDeterminantMap a b c E s := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [rowDeterminantMap_coordinate, rowDeterminantMap_coordinate,
    rowScalar_section_independent a b c E s t]

end Generic
end ArithCoh.DRR.InsertionMaps
