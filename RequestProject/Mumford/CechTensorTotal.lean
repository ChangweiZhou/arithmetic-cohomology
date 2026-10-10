module

public import RequestProject.SerreLambda.FullCechFlatness
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The actual tensor total of full finite-cover Cech complexes

The total retains every degree of both genuine full Cech complexes. Its
differential is the signed tensor differential, and maps of the original
complexes induce genuine maps of this total. No geometric Kunneth comparison
or tensor preservation of quasi-isomorphisms is assumed or asserted here.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace ArithCoh.Mumford.CechTensorTotal

universe u

/-- The genuine cochain sign on natural degrees. -/
instance upNatTensorSigns : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    dsimp
    rw [pow_add, pow_one, mul_neg, mul_one]

@[simp] theorem cochainSign (q : ℕ) :
    (ComplexShape.up ℕ).ε q = (-1 : ℤˣ) ^ q := rfl

variable {R : Type u} [CommRing R]

instance tensorFunctor_additive : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext M
    exact MonoidalPreadditive.add_whiskerRight (X := M) f g

/-- The actual direct-sum total of the tensor bicomplex, with all degrees retained. -/
abbrev tensorTotal (C D : CochainComplex (ModuleCat.{u} R) ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  HomologicalComplex.tensorObj C D

/-- The actual map induced by the original two cochain maps. -/
abbrev tensorTotalMap {C D E F : CochainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ E) (g : D ⟶ F) : tensorTotal C D ⟶ tensorTotal E F :=
  HomologicalComplex.tensorHom f g

/-- Include the genuine bidegree summand in its genuine total degree. -/
abbrev summand (C D : CochainComplex (ModuleCat.{u} R) ℕ) (p q n : ℕ)
    (h : p + q = n) : C.X p ⊗ D.X q ⟶ (tensorTotal C D).X n :=
  HomologicalComplex.ιTensorObj C D p q n h

@[reassoc] theorem tensorTotalMap_summand
    {C D E F : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ E) (g : D ⟶ F)
    (p q n : ℕ) (h : p + q = n) :
    summand C D p q n h ≫ (tensorTotalMap f g).f n =
      (f.f p ⊗ₘ g.f q) ≫ summand E F p q n h := by
  rw [HomologicalComplex.ι_mapBifunctorMap]
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

/-- The total differential on a genuine summand retains both signed directions. -/
@[reassoc] theorem summand_differential
    (C D : CochainComplex (ModuleCat.{u} R) ℕ) (p q n : ℕ) (h : p + q = n) :
    summand C D p q n h ≫ (tensorTotal C D).d n (n + 1) =
      (C.d p (p + 1) ▷ D.X q) ≫ summand C D (p + 1) q (n + 1) (by omega) +
      ((-1 : ℤˣ) ^ p) •
        ((C.X p ◁ D.d q (q + 1)) ≫ summand C D p (q + 1) (n + 1) (by omega)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show p + 1 = p + 1 from rfl)
      q (n + 1) (by change p + 1 + q = n + 1; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ p (show q + 1 = q + 1 from rfl)
      (n + 1) (by change p + (q + 1) = n + 1; omega)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ p) • _ = _
  rw [one_smul]
  rfl

open ArithCoh.SerreLambda ArithCoh.Curves

variable {X Y : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι]

/-- The tensor total of precisely the two actual affine-atlas Cech complexes. -/
abbrev fullProductTensorTotal : CochainComplex (ModuleCat.{u} R) ℕ :=
  tensorTotal (fullAtlasCechComplex f F UX) (fullAtlasCechComplex g G UY)

end ArithCoh.Mumford.CechTensorTotal
