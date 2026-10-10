module

public import RequestProject.Mumford.FiniteBicomplexAcyclic
public import RequestProject.SerreLambda.FullCechFlatness

/-!
# Actual sheaf Cech totals on an arbitrary finite affine atlas

The geometric construction is attached to the original scheme, structure
morphism and finite atlas. Applying it to a genuine sheaf complex constructs
the original section bicomplex and its Koszul total. The horizontal support
bound follows from the actual finite index set. This generalizes the existing
projective-space construction needed for the product rectangle comparison.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.PNSerre
  ArithCoh.PNCoh ArithCoh.CechSys ArithCoh.SerreLambda

namespace ArithCoh.Mumford.AtlasCechTotal

variable {R : Type} [CommRing R] {X : Scheme}
  (f : X ⟶ Spec (.of R)) (U : FiniteAffineCover X)
  [LinearOrder U.ι] [Fintype U.ι]

/-- The actual full atlas construction with the original sheaf maps. -/
def atlasFunctor : X.Modules ⥤ CochainComplex (ModuleCat R) ℕ where
  obj F := fullAtlasCechComplex f F U
  map {F G} h := sheafCechComplexMap
    (baseAction (baseHom f) F) (stdSys (⊤ : X.Opens) U.U)
    (baseAction (baseHom f) G) ((SheafOfModules.toSheaf _).map h)
    (toSheaf_map_baseAct_comm _ h)
  map_id F := by ext q z; rfl
  map_comp h h' := by ext q z; rfl

instance : (atlasFunctor f U).Additive where
  map_add := by intro F G h h'; ext q z; rfl

/-- Extension by zero of the same genuine atlas complex. -/
def atlasFunctorZ : X.Modules ⥤ CochainComplex (ModuleCat R) ℤ :=
  atlasFunctor f U ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)

instance : (atlasFunctorZ f U).Additive := by
  dsimp only [atlasFunctorZ]
  infer_instance

/-- The actual Cech degree is outside the actual sheaf-complex degree. -/
def atlasBicomplexFunctor : CochainComplex X.Modules ℤ ⥤
    HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ) :=
  (atlasFunctorZ f U).mapHomologicalComplex (.up ℤ) ⋙
    HomologicalComplex₂.flipFunctor (ModuleCat R) (.up ℤ) (.up ℤ)

theorem atlasBicomplex_component (J : CochainComplex X.Modules ℤ) (p m : ℤ) :
    ((((atlasBicomplexFunctor f U).obj J).X p).X m) =
      ((atlasFunctorZ f U).obj (J.X m)).X p := rfl

theorem atlasBicomplex_outer_d (J : CochainComplex X.Modules ℤ) (p q m : ℤ) :
    ((((atlasBicomplexFunctor f U).obj J).d p q).f m) =
      ((atlasFunctorZ f U).obj (J.X m)).d p q := rfl

theorem atlasBicomplex_inner_d (J : CochainComplex X.Modules ℤ) (p m n : ℤ) :
    ((((atlasBicomplexFunctor f U).obj J).X p).d m n) =
      ((atlasFunctorZ f U).map (J.d m n)).f p := rfl

/-- The genuine coproduct total, with both original differentials. -/
def atlasTotalFunctor : CochainComplex X.Modules ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  atlasBicomplexFunctor f U ⋙ HomologicalComplex₂.totalFunctor (ModuleCat R)
    (.up ℤ) (.up ℤ) (.up ℤ)

abbrev atlasTotal (J : CochainComplex X.Modules ℤ) := (atlasTotalFunctor f U).obj J

abbrev atlasTotalMap {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J') :
    atlasTotal f U J ⟶ atlasTotal f U J' := (atlasTotalFunctor f U).map h

/-- The original cochains vanish outside the actual finite cover bound. -/
theorem atlasFunctor_term_isZero (F : X.Modules) (q : ℕ) (hq : Fintype.card U.ι < q) :
    IsZero (((atlasFunctor f U).obj F).X q) := by
  change IsZero ((systemCechComplex
    (baseCechSystem (baseAction (baseHom f) F) (stdSys (⊤ : X.Opens) U.U))).X q)
  apply systemCechComplex_isZero
  omega

/-- The actual integer bicomplex has finite horizontal support, uniformly in sheaf degree. -/
theorem atlasBicomplex_isZero (J : CochainComplex X.Modules ℤ) (p m : ℤ)
    (hp : p < 0 ∨ (Fintype.card U.ι : ℤ) < p) :
    IsZero ((((atlasBicomplexFunctor f U).obj J).X p).X m) :=
  SerreCechTotalCoordinates.extend_isZero ((atlasFunctor f U).obj (J.X m))
    (Fintype.card U.ι) (atlasFunctor_term_isZero f U (J.X m)) p hp

/-- Actual row exactness suffices for the unchanged actual atlas total. -/
theorem atlasTotal_acyclic_of_rows (J : CochainComplex X.Modules ℤ)
    (hrows : ∀ p : Fin (Fintype.card U.ι + 1),
      (((atlasBicomplexFunctor f U).obj J).X (p : ℤ)).Acyclic) :
    (atlasTotal f U J).Acyclic :=
  FiniteBicomplexAcyclic.total_acyclic_of_rows ((atlasBicomplexFunctor f U).obj J)
    (Fintype.card U.ι) (atlasBicomplex_isZero f U J) hrows

end ArithCoh.Mumford.AtlasCechTotal
