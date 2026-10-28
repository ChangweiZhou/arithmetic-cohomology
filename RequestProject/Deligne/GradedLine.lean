import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.PicardGroup

/-!
# Graded line bundles: a commutative Picard category with the Koszul rule

Deligne §4.1 (D2), over an arbitrary commutative ring `R`. A graded line is a pair `(a, L)` with
`a : ℤ` and `L` an invertible `R`-module. Morphisms `(a, L) → (b, M)` exist only when `a = b`,
and are then the isomorphisms `L ≃ M`. We prove:
* `GrLine R` is a groupoid, with monoidal structure `(a, L) ⊗ (b, M) = (a + b, L ⊗ M)`;
* it is symmetric for the **Koszul rule** `ℓ ⊗ m ↦ (-1)^{ab} m ⊗ ℓ`;
* every object is invertible (`GrLine.inv`), so `GrLine R` is a commutative Picard category
  (`isPicard`);
* `ε((a, L)) = (-1)^a` (`GrLine.epsilon`): the symmetry of `X ⊗ X` is `(-1)^a`.

The degree is a constant integer. Over a disconnected base one would take locally constant
degrees instead.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace ArithCoh.Deligne

/-! ### Picard categories -/

/-- A **(commutative) Picard category**: a monoidal groupoid in which every object has a
tensor inverse. Commutativity is the `SymmetricCategory` structure. -/
class IsPicard (C : Type*) [Category C] [MonoidalCategory C] : Prop where
  isIso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f
  inv : ∀ X : C, ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

/-! ### Graded lines -/

variable (R : Type u) [CommRing R]

/-- A graded line: a degree and an invertible module. -/
structure GrLine where
  deg : ℤ
  L : ModuleCat.{u} R
  [inv : Module.Invertible R L]

attribute [instance] GrLine.inv

variable {R}

namespace GrLine

/-- Morphisms of graded lines. -/
@[ext] structure Hom (X Y : GrLine R) where
  deg_eq : X.deg = Y.deg
  iso : X.L ≅ Y.L

instance : Groupoid (GrLine R) where
  Hom := Hom
  id X := ⟨rfl, Iso.refl _⟩
  comp f g := ⟨f.deg_eq.trans g.deg_eq, f.iso ≪≫ g.iso⟩
  inv f := ⟨f.deg_eq.symm, f.iso.symm⟩
  id_comp f := by ext1; exact Iso.refl_trans _
  comp_id f := by ext1; exact Iso.trans_refl _
  assoc f g h := by ext1; exact Iso.trans_assoc _ _ _
  inv_comp f := by ext1; exact Iso.symm_self_id _
  comp_inv f := by ext1; exact Iso.self_symm_id _

@[simp] lemma id_iso (X : GrLine R) : (𝟙 X : Hom X X).iso = Iso.refl _ := rfl
@[simp] lemma comp_iso {X Y Z : GrLine R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Hom X Z).iso = (f : Hom X Y).iso ≪≫ (g : Hom Y Z).iso := rfl

@[ext] lemma hom_ext {X Y : GrLine R} {f g : X ⟶ Y}
    (h : (f : Hom X Y).iso.hom = (g : Hom X Y).iso.hom) : f = g :=
  Hom.ext (Iso.ext h)

/-- Build an isomorphism of graded lines. -/
def mkIso {X Y : GrLine R} (h : X.deg = Y.deg) (e : X.L ≅ Y.L) : X ≅ Y where
  hom := (⟨h, e⟩ : Hom X Y)
  inv := (⟨h.symm, e.symm⟩ : Hom Y X)
  hom_inv_id := by ext1; exact congrArg Iso.hom (Iso.self_symm_id e)
  inv_hom_id := by ext1; exact congrArg Iso.hom (Iso.symm_self_id e)

@[simp] lemma mkIso_hom_iso {X Y : GrLine R} (h : X.deg = Y.deg) (e : X.L ≅ Y.L) :
    ((mkIso h e).hom : Hom X Y).iso = e := rfl

/-- The forgetful functor to `R`-modules (faithful). -/
def forget : GrLine R ⥤ ModuleCat.{u} R where
  obj X := X.L
  map f := (f : Hom _ _).iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget (R := R)).Faithful where
  map_injective h := hom_ext h

instance tensorInv (X Y : GrLine R) : Module.Invertible R (X.L ⊗ Y.L : ModuleCat R) :=
  inferInstanceAs (Module.Invertible R (X.L ⊗[R] Y.L))

instance unitInv : Module.Invertible R (𝟙_ (ModuleCat.{u} R)) :=
  inferInstanceAs (Module.Invertible R R)

instance : MonoidalCategoryStruct (GrLine R) where
  tensorObj X Y := ⟨X.deg + Y.deg, X.L ⊗ Y.L⟩
  whiskerLeft X _ _ f := (⟨by rw [(f : Hom _ _).deg_eq], whiskerLeftIso X.L (f : Hom _ _).iso⟩ :
    Hom _ _)
  whiskerRight f Y := (⟨by rw [(f : Hom _ _).deg_eq], whiskerRightIso (f : Hom _ _).iso Y.L⟩ :
    Hom _ _)
  tensorHom f g := (⟨by rw [(f : Hom _ _).deg_eq, (g : Hom _ _).deg_eq],
    tensorIso (f : Hom _ _).iso (g : Hom _ _).iso⟩ : Hom _ _)
  tensorUnit := ⟨0, 𝟙_ (ModuleCat.{u} R)⟩
  associator X Y Z := mkIso (add_assoc _ _ _) (α_ X.L Y.L Z.L)
  leftUnitor X := mkIso (zero_add _) (λ_ X.L)
  rightUnitor X := mkIso (add_zero _) (ρ_ X.L)

instance : MonoidalCategory (GrLine R) :=
  Monoidal.induced forget
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by simp; rfl
      whiskerRight_eq := fun _ _ => by simp; rfl
      tensorHom_eq := fun _ _ => by simp; rfl
      associator_eq := fun _ _ _ => by
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        repeat erw [MonoidalCategory.id_tensorHom_id]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rfl
      leftUnitor_eq := fun _ => by
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        repeat erw [MonoidalCategory.id_tensorHom_id]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rfl
      rightUnitor_eq := fun _ => by
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        repeat erw [MonoidalCategory.id_tensorHom_id]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
        rfl }

@[simp] lemma tensorObj_deg (X Y : GrLine R) : (X ⊗ Y).deg = X.deg + Y.deg := rfl
@[simp] lemma tensorObj_L (X Y : GrLine R) : (X ⊗ Y).L = X.L ⊗ Y.L := rfl
@[simp] lemma whiskerLeft_iso (X : GrLine R) {Y Z : GrLine R} (f : Y ⟶ Z) :
    ((X ◁ f : X ⊗ Y ⟶ X ⊗ Z) : Hom _ _).iso.hom = X.L ◁ (f : Hom Y Z).iso.hom := rfl
@[simp] lemma whiskerRight_iso {X Y : GrLine R} (f : X ⟶ Y) (Z : GrLine R) :
    ((f ▷ Z : X ⊗ Z ⟶ Y ⊗ Z) : Hom _ _).iso.hom = (f : Hom X Y).iso.hom ▷ Z.L := rfl
@[simp] lemma associator_hom_iso (X Y Z : GrLine R) :
    ((α_ X Y Z).hom : Hom _ _).iso.hom = (α_ X.L Y.L Z.L).hom := rfl
@[simp] lemma associator_inv_iso (X Y Z : GrLine R) :
    ((α_ X Y Z).inv : Hom _ _).iso.hom = (α_ X.L Y.L Z.L).inv := rfl

/-- The Koszul sign `(-1)^{ab}`. -/
def koz (a b : ℤ) : Rˣ := (-1) ^ (a * b)

lemma koz_add_right (a b c : ℤ) : koz (R := R) a (b + c) = koz a b * koz a c := by
  simp [koz, mul_add, zpow_add]

lemma koz_add_left (a b c : ℤ) : koz (R := R) (a + b) c = koz a c * koz b c := by
  simp [koz, add_mul, zpow_add]

lemma koz_mul_koz (a b : ℤ) : koz (R := R) a b * koz b a = 1 := by
  rw [koz, koz, mul_comm b a, ← zpow_add, ← two_mul, zpow_mul]
  have : ((-1 : Rˣ)) ^ (2 : ℤ) = 1 := by rw [zpow_two, neg_one_mul, neg_neg]
  rw [this, one_zpow]

/-- The Koszul braiding of modules, `ℓ ⊗ m ↦ (-1)^{ab} m ⊗ ℓ`. -/
def braidIso (X Y : GrLine R) : X.L ⊗ Y.L ≅ Y.L ⊗ X.L :=
  ((TensorProduct.comm R X.L Y.L).trans (LinearEquiv.smulOfUnit (koz X.deg Y.deg))).toModuleIso

lemma braidIso_hom_apply (X Y : GrLine R) (x : X.L) (y : Y.L) :
    (braidIso X Y).hom.hom (x ⊗ₜ y) = ((koz X.deg Y.deg : Rˣ) : R) • (y ⊗ₜ x) := rfl

lemma wl_apply (L : ModuleCat.{u} R) {M N : ModuleCat.{u} R} (f : M ⟶ N) (l : L) (m : M) :
    (L ◁ f).hom (l ⊗ₜ m) = l ⊗ₜ f.hom m := rfl
lemma wr_apply {L M : ModuleCat.{u} R} (f : L ⟶ M) (N : ModuleCat.{u} R) (l : L) (n : N) :
    (f ▷ N).hom (l ⊗ₜ n) = f.hom l ⊗ₜ n := rfl
lemma as_hom_apply {M N K : ModuleCat.{u} R} (m : M) (n : N) (k : K) :
    (α_ M N K).hom.hom ((m ⊗ₜ n) ⊗ₜ k) = m ⊗ₜ (n ⊗ₜ k) := rfl
lemma as_inv_apply {M N K : ModuleCat.{u} R} (m : M) (n : N) (k : K) :
    (α_ M N K).inv.hom (m ⊗ₜ (n ⊗ₜ k)) = (m ⊗ₜ n) ⊗ₜ k := rfl

/-- The Koszul braiding of graded lines. -/
def braiding (X Y : GrLine R) : X ⊗ Y ≅ Y ⊗ X := mkIso (add_comm _ _) (braidIso X Y)

@[simp] lemma braiding_hom_iso (X Y : GrLine R) :
    ((braiding X Y).hom : Hom _ _).iso.hom = (braidIso X Y).hom := rfl

lemma deg_eq_of {X Y : GrLine R} (f : X ⟶ Y) : X.deg = Y.deg := (f : Hom X Y).deg_eq

lemma hom_smul_apply {M N : ModuleCat.{u} R} (f : M ⟶ N) (r : R) (m : M) :
    f.hom (r • m) = r • f.hom m := map_smul _ _ _

instance : BraidedCategory (GrLine R) where
  braiding := braiding
  braiding_naturality_right X Y Z f := by
    ext1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    simp only [comp_iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      whiskerLeft_iso, braiding_hom_iso, whiskerRight_iso]
    have e1 : (braidIso X Z).hom.hom ((X.L ◁ (f : Hom Y Z).iso.hom).hom (x ⊗ₜ y)) =
        ((koz X.deg Z.deg : Rˣ) : R) • ((f : Hom Y Z).iso.hom.hom y ⊗ₜ x) := rfl
    have e2 : ((f : Hom Y Z).iso.hom ▷ X.L).hom ((braidIso X Y).hom.hom (x ⊗ₜ y)) =
        ((koz X.deg Y.deg : Rˣ) : R) • ((f : Hom Y Z).iso.hom.hom y ⊗ₜ x) := by
      rw [braidIso_hom_apply, hom_smul_apply]; rfl
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [deg_eq_of f]
  braiding_naturality_left {X Y} f Z := by
    ext1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    simp only [comp_iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      whiskerLeft_iso, braiding_hom_iso, whiskerRight_iso]
    have e1 : (braidIso Y Z).hom.hom (((f : Hom X Y).iso.hom ▷ Z.L).hom (x ⊗ₜ y)) =
        ((koz Y.deg Z.deg : Rˣ) : R) • (y ⊗ₜ (f : Hom X Y).iso.hom.hom x) := rfl
    have e2 : (Z.L ◁ (f : Hom X Y).iso.hom).hom ((braidIso X Z).hom.hom (x ⊗ₜ y)) =
        ((koz X.deg Z.deg : Rˣ) : R) • (y ⊗ₜ (f : Hom X Y).iso.hom.hom x) := by
      rw [braidIso_hom_apply, hom_smul_apply]; rfl
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [deg_eq_of f]
  hexagon_forward X Y Z := by
    ext1
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro x y z
    simp only [comp_iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      whiskerLeft_iso, braiding_hom_iso, whiskerRight_iso, associator_hom_iso]
    have e1 : (α_ Y.L Z.L X.L).hom.hom ((braidIso X (Y ⊗ Z)).hom.hom
        ((α_ X.L Y.L Z.L).hom.hom ((x ⊗ₜ y) ⊗ₜ z))) =
        ((koz X.deg (Y.deg + Z.deg) : Rˣ) : R) • (y ⊗ₜ (z ⊗ₜ x)) := by
      rw [as_hom_apply]
      erw [braidIso_hom_apply]
      rw [hom_smul_apply]; rfl
    have e2 : (Y.L ◁ (braidIso X Z).hom).hom ((α_ Y.L X.L Z.L).hom.hom
        (((braidIso X Y).hom ▷ Z.L).hom ((x ⊗ₜ y) ⊗ₜ z))) =
        ((koz X.deg Y.deg : Rˣ) : R) • ((koz X.deg Z.deg : Rˣ) : R) • (y ⊗ₜ (z ⊗ₜ x)) := by
      rw [wr_apply, braidIso_hom_apply, ← smul_tmul', hom_smul_apply, hom_smul_apply, as_hom_apply,
        wl_apply, braidIso_hom_apply, tmul_smul]
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [smul_smul, koz_add_right, Units.val_mul]
  hexagon_reverse X Y Z := by
    ext1
    apply ModuleCat.MonoidalCategory.tensor_ext₃
    intro x y z
    simp only [comp_iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      whiskerLeft_iso, braiding_hom_iso, whiskerRight_iso, associator_inv_iso]
    have e1 : (α_ Z.L X.L Y.L).inv.hom ((braidIso (X ⊗ Y) Z).hom.hom
        ((α_ X.L Y.L Z.L).inv.hom (x ⊗ₜ (y ⊗ₜ z)))) =
        ((koz (X.deg + Y.deg) Z.deg : Rˣ) : R) • ((z ⊗ₜ x) ⊗ₜ y) := by
      rw [as_inv_apply]
      erw [braidIso_hom_apply]
      rw [hom_smul_apply]; rfl
    have e2 : ((braidIso X Z).hom ▷ Y.L).hom ((α_ X.L Z.L Y.L).inv.hom
        ((X.L ◁ (braidIso Y Z).hom).hom (x ⊗ₜ (y ⊗ₜ z)))) =
        ((koz Y.deg Z.deg : Rˣ) : R) • ((koz X.deg Z.deg : Rˣ) : R) • ((z ⊗ₜ x) ⊗ₜ y) := by
      rw [wl_apply, braidIso_hom_apply, tmul_smul, hom_smul_apply, hom_smul_apply, as_inv_apply,
        wr_apply, braidIso_hom_apply, ← smul_tmul']
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [smul_smul, koz_add_left, Units.val_mul, mul_comm]

instance : SymmetricCategory (GrLine R) where
  symmetry X Y := by
    ext1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have e1 : (braidIso Y X).hom.hom ((braidIso X Y).hom.hom (x ⊗ₜ y)) =
        ((koz X.deg Y.deg : Rˣ) : R) • ((koz Y.deg X.deg : Rˣ) : R) • (x ⊗ₜ y) := by
      rw [braidIso_hom_apply, hom_smul_apply, braidIso_hom_apply]
    refine e1.trans ?_
    rw [smul_smul, ← Units.val_mul, koz_mul_koz, Units.val_one, one_smul]
    rfl

/-- The inverse of a graded line: `(-a, Lᵛ)`. -/
def dual (X : GrLine R) : GrLine R where
  deg := -X.deg
  L := ModuleCat.of R (Module.Dual R X.L)
  inv := inferInstanceAs (Module.Invertible R (Module.Dual R X.L))

/-- `X ⊗ Xᵛ ≅ 𝟙`. -/
def tensorDual (X : GrLine R) : X ⊗ dual X ≅ 𝟙_ (GrLine R) :=
  mkIso (add_neg_cancel _)
    ((TensorProduct.comm R X.L (Module.Dual R X.L)).trans
      (Module.Invertible.linearEquiv R X.L)).toModuleIso

/-- **Graded lines form a commutative Picard category.** -/
instance isPicard : IsPicard (GrLine R) where
  isIso f := inferInstance
  inv X := ⟨dual X, ⟨tensorDual X⟩⟩

lemma neg_one_zpow_mul_self (a : ℤ) : ((-1 : Rˣ)) ^ (a * a) = (-1) ^ a := by
  have h : a * a = a + (a - 1) * (a - 1 + 1) := by ring
  rw [h, zpow_add, (Int.even_mul_succ_self (a - 1)).neg_one_zpow, mul_one]

/-- **`ε((a, L)) = (-1)^a`**: the symmetry of `X ⊗ X` is multiplication by `(-1)^a`. -/
theorem epsilon (X : GrLine R) :
    ((β_ X X).hom : Hom _ _).iso.hom.hom = (((-1 : Rˣ) ^ X.deg : Rˣ) : R) • LinearMap.id := by
  refine TensorProduct.ext' (R := R) fun (x : X.L) (y : X.L) => ?_
  have h := congrArg (fun e : X.L ⊗[R] X.L ≃ₗ[R] X.L ⊗[R] X.L => e (y ⊗ₜ x))
    (Module.Invertible.tensorProductComm_eq_refl R X.L)
  simp only [TensorProduct.comm_tmul, LinearEquiv.refl_apply] at h
  change ((koz X.deg X.deg : Rˣ) : R) • (y ⊗ₜ[R] x) = _
  rw [koz, neg_one_zpow_mul_self, h]
  rfl

end GrLine

end ArithCoh.Deligne
