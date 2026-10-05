module

public import RequestProject.PNSerreDuality.SheafCechComplex
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import Mathlib.Algebra.Homology.TotalComplex

/-! The existing actual sheaf Cech complexes form an additive functor.
Flipping the resulting bicomplex places Cech degree outside and sheaf degree
inside, so Mathlib's total uses dCech + (-1)^p dSheaf. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ)

/-- The actual existing Cech construction, with its original maps and differential. -/
def serreSheafCechFunctor :
    (space R N).Modules ⥤ CochainComplex (ModuleCat R) ℕ where
  obj F := sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)
  map {F G} f := sheafCechComplexMap
    (baseAction (pnBase R N) F) (pnSys R N) (baseAction (pnBase R N) G)
    ((SheafOfModules.toSheaf _).map f) (toSheaf_map_baseAct_comm _ f)
  map_id F := by
    ext q z
    rfl
  map_comp f g := by
    ext q z
    rfl

/-- Its components are the already defined actual module-Cech section maps. -/
theorem serreSheafCechFunctor_map_f {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ) :
    (((serreSheafCechFunctor R N).map f).f q).hom = moduleCechLinearMap f q := rfl

instance : (serreSheafCechFunctor R N).Additive where
  map_add {F G f g} := by
    ext q z
    rfl

/-- The unchanged existing Cech complex extended by zero to integer degrees. -/
def serreSheafCechFunctorZ :
    (space R N).Modules ⥤ CochainComplex (ModuleCat R) ℤ :=
  serreSheafCechFunctor R N ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)

instance : (serreSheafCechFunctorZ R N).Additive := by
  dsimp only [serreSheafCechFunctorZ]
  infer_instance

@[simp] theorem serreSheafCechFunctorZ_obj (F : (space R N).Modules) :
    (serreSheafCechFunctorZ R N).obj F =
      sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N) := rfl

/-- The literal Cech bicomplex with Cech p outside and sheaf-complex m inside. -/
def serreCechBicomplexFunctor :
    CochainComplex (space R N).Modules ℤ ⥤
      HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (serreSheafCechFunctorZ R N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex₂.flipFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

/-- The original section-complex object in every actual bidegree. -/
theorem serreCechBicomplexFunctor_X (J : CochainComplex (space R N).Modules ℤ) (p m : ℤ) :
    (((serreCechBicomplexFunctor R N).obj J).X p).X m =
      ((serreSheafCechFunctorZ R N).obj (J.X m)).X p := rfl

/-- The outer differential is precisely the original Cech differential. -/
theorem serreCechBicomplexFunctor_outer_d (J : CochainComplex (space R N).Modules ℤ)
    (p p' m : ℤ) :
    (((serreCechBicomplexFunctor R N).obj J).d p p').f m =
      ((serreSheafCechFunctorZ R N).obj (J.X m)).d p p' := rfl

/-- The inner differential is precisely the Cech map of the original sheaf map. -/
theorem serreCechBicomplexFunctor_inner_d (J : CochainComplex (space R N).Modules ℤ)
    (p m m' : ℤ) :
    (((serreCechBicomplexFunctor R N).obj J).X p).d m m' =
      ((serreSheafCechFunctorZ R N).map (J.d m m')).f p := rfl

/-- Totalization of these actual bicomplexes, without replacing any component. -/
def serreCechTotalFunctor :
    CochainComplex (space R N).Modules ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  serreCechBicomplexFunctor R N ⋙
    HomologicalComplex₂.totalFunctor (ModuleCat R)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

/-- The actual total complex to be applied to the canonical truncation span. -/
def serreCechTotal (J : CochainComplex (space R N).Modules ℤ) :
    CochainComplex (ModuleCat R) ℤ := (serreCechTotalFunctor R N).obj J

/-- The induced total map comes from the original sheaf chain map. -/
def serreCechTotalMap {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J') :
    serreCechTotal R N J ⟶ serreCechTotal R N J' := (serreCechTotalFunctor R N).map f

end ArithCoh.SerreLambda
