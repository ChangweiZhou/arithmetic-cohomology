module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Integer-graded cochain complexes cut out of one ambient module, and shifted linear duals

Two small pieces of homological algebra used by the derived Serre duality on `ℙᴺ`.

* `GradedCx A`: a family of submodules `X k ⊆ A` (`k : ℤ`) of one ambient module together
  with degree-wise endomorphisms `D k` of `A` mapping `X k` into `X (k+1)` and squaring to zero
  on `X k`. It is an actual `CochainComplex (ModuleCat R) ℤ` (`GradedCx.complex`). Chain maps
  and homotopies between such complexes are produced from ambient linear maps
  (`GradedCx.hom`, `GradedCx.homotopy`). Since all terms live in one module, no transport
  along equalities of degrees is ever needed.
* `dualCx K N`: the `N`-shifted linear dual of a complex, `(dualCx K N)^k = Hom_R(K^{N-k}, R)`
  with differential `(-1)^{N-k}` times the transpose. It is functorial (`dualCxMap`),
  transports homotopies (`dualCxHomotopy`) and homotopy equivalences
  (`dualCxHomotopyEquiv`). Chain maps into it are produced from degree-wise pairings
  (`GradedCx.toDualCx`).

Nothing here is specific to `ℙᴺ`, and no duality statement is asserted.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ArithCoh.PNSerre

universe u

variable {R : Type u} [CommRing R]

/-- A cochain complex presented by submodules of one ambient module. -/
structure GradedCx (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] where
  /-- The term in degree `k`. -/
  X : ℤ → Submodule R A
  /-- The differential leaving degree `k`, as an endomorphism of the ambient module. -/
  D : ℤ → A →ₗ[R] A
  D_mem : ∀ k x, x ∈ X k → D k x ∈ X (k + 1)
  D_D : ∀ k x, x ∈ X k → D (k + 1) (D k x) = 0

namespace GradedCx

variable {A : Type u} [AddCommGroup A] [Module R A] (K : GradedCx R A)

/-- The restricted differential `X i → X j`; it is zero unless `j = i + 1`. -/
def dLin (i j : ℤ) : K.X i →ₗ[R] K.X j where
  toFun x := ⟨if i + 1 = j then K.D i x else 0, by
    split_ifs with h
    · subst h; exact K.D_mem i x x.2
    · exact zero_mem _⟩
  map_add' x y := by
    apply Subtype.ext
    split_ifs <;> simp
  map_smul' r x := by
    apply Subtype.ext
    split_ifs <;> simp

@[simp] lemma dLin_apply (i j : ℤ) (x : K.X i) :
    (K.dLin i j x : A) = if i + 1 = j then K.D i x else 0 := rfl

/-- The actual cochain complex. -/
abbrev complex : CochainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R (K.X k)
  d i j := ModuleCat.ofHom (K.dLin i j)
  shape i j h := by
    ext x
    simp only [ModuleCat.hom_ofHom, dLin_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      Submodule.coe_zero]
    rw [if_neg (show ¬ (i + 1 = j) from h)]
  d_comp_d' i j k hij hjk := by
    ext x
    simp only [ComplexShape.up_Rel] at hij hjk
    subst hij hjk
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, dLin_apply,
      if_true, ModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero]
    exact K.D_D i x x.2

lemma complex_X (k : ℤ) : K.complex.X k = ModuleCat.of R (K.X k) := rfl

@[simp] lemma complex_d_apply (i j : ℤ) (x : K.X i) :
    Subtype.val ((K.complex.d i j).hom x) = if i + 1 = j then K.D i x else 0 := rfl

lemma complex_d_succ_apply (i : ℤ) (x : K.X i) :
    Subtype.val ((K.complex.d i (i + 1)).hom x) = K.D i x := by
  rw [complex_d_apply, if_pos rfl]

variable {B : Type u} [AddCommGroup B] [Module R B]

/-- A chain map from ambient linear maps preserving the grading and the differentials. -/
def hom (L : GradedCx R B) (f : ℤ → A →ₗ[R] B) (f_mem : ∀ k x, x ∈ K.X k → f k x ∈ L.X k)
    (f_D : ∀ k x, x ∈ K.X k → f (k + 1) (K.D k x) = L.D k (f k x)) :
    K.complex ⟶ L.complex where
  f k := ModuleCat.ofHom
    { toFun := fun x => ⟨f k x.1, f_mem k x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (f k) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (f k) r x.1) }
  comm' i j hij := by
    ext x
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    change Subtype.val ((L.complex.d i (i + 1)).hom (⟨f i x.1, f_mem i x.1 x.2⟩ : L.X i)) =
      f (i + 1) (Subtype.val ((K.complex.d i (i + 1)).hom x))
    rw [complex_d_succ_apply, complex_d_succ_apply]
    exact (f_D i x.1 x.2).symm

@[simp] lemma hom_f_apply (L : GradedCx R B) (f : ℤ → A →ₗ[R] B) (f_mem) (f_D) (k : ℤ) (x : K.X k) :
    Subtype.val (((K.hom L f f_mem f_D).f k).hom x) = f k x := rfl

/-- The restriction of an ambient map `A → B` to a map `X i → Y j` that is used only when
`j + 1 = i` (otherwise zero). -/
def homotopyLin (L : GradedCx R B) (h : ℤ → A →ₗ[R] B)
    (h_mem : ∀ k x, x ∈ K.X k → h k x ∈ L.X (k - 1)) (i j : ℤ) : K.X i →ₗ[R] L.X j where
  toFun x := ⟨if j + 1 = i then h i x else 0, by
    split_ifs with hji
    · have := h_mem i x x.2
      rwa [show i - 1 = j by omega] at this
    · exact zero_mem _⟩
  map_add' x y := by
    apply Subtype.ext
    split_ifs <;> simp
  map_smul' r x := by
    apply Subtype.ext
    split_ifs <;> simp

/-- A homotopy from an ambient degree-lowering map satisfying
`f - g = D h + h D` on every term. -/
def homotopy {L : GradedCx R B} {φ ψ : K.complex ⟶ L.complex} (h : ℤ → A →ₗ[R] B)
    (h_mem : ∀ k x, x ∈ K.X k → h k x ∈ L.X (k - 1))
    (h_comm : ∀ k (x : K.X k),
      Subtype.val ((φ.f k).hom x) =
        h (k + 1) (K.D k x) + L.D (k - 1) (h k x) + Subtype.val ((ψ.f k).hom x)) :
    Homotopy φ ψ where
  hom i j := ModuleCat.ofHom (K.homotopyLin L h h_mem i j)
  zero i j hij := by
    ext x
    simp only [ComplexShape.up_Rel] at hij
    change (if j + 1 = i then h i x.1 else 0) = 0
    rw [if_neg hij]
  comm k := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (k - 1) k by simp)]
    ext x
    rw [h_comm k x]
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, Submodule.coe_add]
    congr 2
    · change h (k + 1) (K.D k x.1) =
        (if k + 1 = k + 1 then h (k + 1) (Subtype.val ((K.complex.d k (k + 1)).hom x)) else 0)
      rw [if_pos rfl, complex_d_succ_apply]
    · change L.D (k - 1) (h k x.1) =
        Subtype.val ((L.complex.d (k - 1) k).hom (K.homotopyLin L h h_mem k (k - 1) x))
      rw [complex_d_apply, if_pos (by omega)]
      change L.D (k - 1) (h k x.1) = L.D (k - 1) (if k - 1 + 1 = k then h k x.1 else 0)
      rw [if_pos (by omega)]

end GradedCx

/-! ### The shifted linear dual -/

section Dual

variable (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ)

/-- **The `N`-shifted linear dual** `(dualCx K N)^k = Hom_R(K^{N-k}, R)`, with differential
`(-1)^{N-k}` times the transpose of `K`'s differential. -/
abbrev dualCx : CochainComplex (ModuleCat.{u} R) ℤ where
  X k := ModuleCat.of R (Module.Dual R (K.X (N - k)))
  d i j := ModuleCat.ofHom (((N - i).negOnePow : ℤ) • (K.d (N - j) (N - i)).hom.dualMap)
  shape i j h := by
    have : K.d (N - j) (N - i) = 0 := K.shape _ _ (by simp at h ⊢; omega)
    rw [this]
    ext φ x
    simp
  d_comp_d' i j k _ _ := by
    ext φ x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.dualMap_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      map_zsmul]
    have := congrArg (fun g => g.hom x) (K.d_comp_d (N - k) (N - j) (N - i))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    rw [this, map_zero, smul_zero, smul_zero]

variable {K L M N}

lemma dualCx_d_apply (i j : ℤ) (φ : (dualCx K N).X i) (x : K.X (N - j)) :
    ((dualCx K N).d i j).hom φ x =
      ((N - i).negOnePow : ℤ) • (φ : Module.Dual R (K.X (N - i))) ((K.d (N - j) (N - i)).hom x) :=
  rfl

/-- `ε * ε = 1` for a sign `ε = (-1)^n`, acting on any additive group. -/
lemma negOnePow_mul_self_zsmul {M : Type*} [AddCommGroup M] (n : ℤ) (a : M) :
    ((n.negOnePow : ℤ) * (n.negOnePow : ℤ)) • a = a := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- Functoriality of the shifted dual (contravariant). -/
def dualCxMap (f : K ⟶ L) : dualCx L N ⟶ dualCx K N where
  f k := ModuleCat.ofHom (f.f (N - k)).hom.dualMap
  comm' i j _ := by
    ext φ x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.dualMap_apply]
    have := congrArg (fun g => g.hom x) (f.comm (N - j) (N - i))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this]

@[simp] lemma dualCxMap_f_apply (f : K ⟶ L) (k : ℤ) (φ : (dualCx L N).X k) (x : K.X (N - k)) :
    ((dualCxMap (N := N) f).f k).hom φ x = φ ((f.f (N - k)).hom x) :=
  rfl

lemma dualCxMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    dualCxMap (N := N) (f ≫ g) = dualCxMap g ≫ dualCxMap f := by
  ext k φ x
  rfl

lemma dualCxMap_id : dualCxMap (N := N) (𝟙 K) = 𝟙 (dualCx K N) := by
  ext k φ x
  rfl

lemma dualCxMap_add (f g : K ⟶ L) :
    dualCxMap (N := N) (f + g) = dualCxMap f + dualCxMap g := by
  ext k φ x
  change φ (((f + g).f (N - k)).hom x) = φ ((f.f (N - k)).hom x) + φ ((g.f (N - k)).hom x)
  rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply, map_add]

/-- **The shifted dual transports homotopies.** -/
def dualCxHomotopy {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (dualCxMap (N := N) f) (dualCxMap (N := N) g) where
  hom i j := ModuleCat.ofHom (((N - j).negOnePow : ℤ) • (h.hom (N - j) (N - i)).hom.dualMap)
  zero i j hij := by
    rw [h.zero (N - j) (N - i) (by simp at hij ⊢; omega)]
    ext φ x
    simp
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    have hc := h.comm (N - i)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (N - i) (N - (i - 1)) by simp; omega),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (N - (i + 1)) (N - i) by simp; omega)] at hc
    ext φ x
    have hx := congrArg (fun t => φ (t.hom x)) hc
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply, map_add] at hx
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
      map_zsmul, smul_smul, negOnePow_mul_self_zsmul]
    change φ ((f.f (N - i)).hom x) = _ + _ + φ ((g.f (N - i)).hom x)
    rw [hx]
    abel

/-- **The shifted dual transports homotopy equivalences.** -/
def dualCxHomotopyEquiv (e : HomotopyEquiv K L) : HomotopyEquiv (dualCx L N) (dualCx K N) where
  hom := dualCxMap e.hom
  inv := dualCxMap e.inv
  homotopyHomInvId := by
    rw [← dualCxMap_comp, ← dualCxMap_id]
    exact dualCxHomotopy e.homotopyInvHomId
  homotopyInvHomId := by
    rw [← dualCxMap_comp, ← dualCxMap_id]
    exact dualCxHomotopy e.homotopyHomInvId

end Dual

namespace GradedCx

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- **A chain map into a shifted dual from degree-wise pairings.** `P k y x` pairs `y` of degree
`k` with `x` of degree `N - k`; the compatibility is
`P (i+1) (D y) x = (-1)^{N-i} P i y (D x)`. -/
def toDualCx (Y : GradedCx R B) (X : GradedCx R A) (N : ℤ) (P : ℤ → B →ₗ[R] A →ₗ[R] R)
    (hP : ∀ i y x, y ∈ Y.X i → x ∈ X.X (N - (i + 1)) →
      P (i + 1) (Y.D i y) x = ((N - i).negOnePow : ℤ) • P i y (X.D (N - (i + 1)) x)) :
    Y.complex ⟶ dualCx X.complex N where
  f k := ModuleCat.ofHom
    { toFun := fun y => (P k y.1).comp (X.X (N - k)).subtype
      map_add' := fun y y' => by
        ext x
        simp
      map_smul' := fun r y => by
        ext x
        simp }
  comm' i j hij := by
    ext y x
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    change ((N - i).negOnePow : ℤ) •
        P i y.1 (Subtype.val ((X.complex.d (N - (i + 1)) (N - i)).hom x)) =
      P (i + 1) (Subtype.val ((Y.complex.d i (i + 1)).hom y)) x.1
    rw [complex_d_succ_apply, X.complex_d_apply, if_pos (by omega)]
    exact (hP i y.1 x.1 y.2 x.2).symm

@[simp] lemma toDualCx_f_apply (Y : GradedCx R B) (X : GradedCx R A) (N : ℤ)
    (P : ℤ → B →ₗ[R] A →ₗ[R] R) (hP) (k : ℤ) (y : Y.X k) (x : X.X (N - k)) :
    ((Y.toDualCx X N P hP).f k).hom y x = P k y x := rfl

end GradedCx

end ArithCoh.PNSerre
