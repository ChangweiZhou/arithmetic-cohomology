import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.SerreLambda.S3BSerreCechDifferential
import RequestProject.SerreLambda.S3BSerreCechSingle

/-! SOURCE ONLY / UNCOMPILED. The actual Cech-degree-zero singleton of the
original sheaf total. This particular map is used before taking the germ at
the chosen original Cartier point. It keeps the original cochain, including
all higher Cech components, and discards those components only through the
actual total projection. No new Cech model or trace map is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.SheafCech
open ArithCoh.CechSys ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (a : Fin (C.dimension+1))
local notation "R" => 𝓞 K
local notation "N" => C.dimension
local notation "V" => stdInter R N {a}

/-- Actual singleton section evaluation with its original base action. -/
def originalCartierSingletonFunctor : (space R N).Modules ⥤ ModuleCat R where
  obj M := ModuleCat.of R (RSec (baseAction (pnBase R N) M) V)
  map {M M'} u := ModuleCat.ofHom
    ((baseCechSystemMap (baseAction (pnBase R N) M) (pnSys R N)
      (baseAction (pnBase R N) M') ((SheafOfModules.toSheaf _).map u)
      (toSheaf_map_baseAct_comm _ u)).app {a})
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl
instance : (originalCartierSingletonFunctor C a).Additive where
  map_add := by intros; ext x; rfl

private def cartierSingletonExtract (M : (space R N).Modules) :
    ((serreSheafCechFunctor R N).obj M).X 0 ⟶
      (originalCartierSingletonFunctor C a).obj M :=
  ModuleCat.ofHom
    { toFun := fun z => z.val {a}
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def cartierTotalSingletonTerm
    (J : CochainComplex (space R N).Modules ℤ) (n : ℤ) :
    (serreCechTotal R N J).X n ⟶ (originalCartierSingletonFunctor C a).obj (J.X n) :=
  serreCechComponentProjection R N J n ⟨0, Nat.zero_lt_succ _⟩ ≫
    eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0)
      (sub_zero n)) ≫ cartierSingletonExtract C a (J.X n)

private theorem cartierTotalSingleton_transport
    (J : CochainComplex (space R N).Modules ℤ) (n m m' : ℤ) (hm : m = n) (hm' : m' = n + 1)
    (y : ((serreSheafCechFunctor R N).obj (J.X m)).X 0) :
    cartierSingletonExtract C a (J.X (n + 1))
      (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0) hm')
        (((serreSheafCechFunctor R N).map (J.d m m')).f 0 y)) =
      (originalCartierSingletonFunctor C a).map (J.d n (n + 1))
        (cartierSingletonExtract C a (J.X n)
          (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0) hm)
            y)) := by
  subst hm hm'
  simp only [eqToHom_refl, ModuleCat.id_apply]
  rfl

private theorem cartierTotalSingletonTerm_d
    (J : CochainComplex (space R N).Modules ℤ) (n : ℤ) :
    (serreCechTotal R N J).d n (n+1) ≫ cartierTotalSingletonTerm C a J (n+1) =
      cartierTotalSingletonTerm C a J n ≫
        (originalCartierSingletonFunctor C a).map (J.d n (n+1)) := by
  apply ModuleCat.hom_ext
  ext x
  have h := serreCechTotal_d_projection_of_lower_zero R N J n
    ⟨0, Nat.zero_lt_succ _⟩ x (fun b hb => absurd hb (Nat.not_lt_zero _))
  simp only [cartierTotalSingletonTerm, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h]
  have h0 : (((⟨0, Nat.zero_lt_succ _⟩ : Fin (N + 1)) : ℕ) : ℤ).negOnePow = 1 := by
    simp
  rw [h0, one_smul]
  exact cartierTotalSingleton_transport C a J n _ _ (sub_zero n) (sub_zero (n + 1)) _

/-- This is the literal projection to Cech degree zero and then the chosen
original singleton. It is a chain map because no negative Cech degree feeds
zero. The sheaf differential therefore occurs with sign +1. -/
def originalCartierTotalSingleton
    (J : CochainComplex (space R N).Modules ℤ) :
    serreCechTotal R N J ⟶
      ((originalCartierSingletonFunctor C a).mapHomologicalComplex (ComplexShape.up ℤ)).obj J where
  f := cartierTotalSingletonTerm C a J
  comm' i j hij := by
    have hj : j = i+1 := hij.symm
    subst j
    exact (cartierTotalSingletonTerm_d C a J i).symm

private theorem cartierTotalSingleton_natural_transport
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J') (n m : ℤ) (hm : m = n)
    (y : ((serreSheafCechFunctor R N).obj (J.X m)).X 0) :
    cartierSingletonExtract C a (J'.X n)
      (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J'.X k)).X 0) hm)
        (((serreSheafCechFunctor R N).map (f.f m)).f 0 y)) =
      (originalCartierSingletonFunctor C a).map (f.f n)
        (cartierSingletonExtract C a (J.X n)
          (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0) hm)
            y)) := by
  subst hm
  simp only [eqToHom_refl, ModuleCat.id_apply]
  rfl

/-- Actual singleton extraction commutes with every original sheaf-chain
map, including both truncation inclusions and both fixed quotient roofs. -/
@[reassoc] theorem originalCartierTotalSingleton_natural
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J') :
    serreCechTotalMap R N f ≫ originalCartierTotalSingleton C a J' =
      originalCartierTotalSingleton C a J ≫
        ((originalCartierSingletonFunctor C a).mapHomologicalComplex (ComplexShape.up ℤ)).map f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext x
  have h := congrArg (fun g => g.hom x)
    (serreCechTotalMap_projection R N f n ⟨0, Nat.zero_lt_succ _⟩)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change cartierSingletonExtract C a (J'.X n)
      (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J'.X k)).X 0)
        (sub_zero n)) ((serreCechComponentProjection R N J' n ⟨0, Nat.zero_lt_succ _⟩).hom
        (((serreCechTotalMap R N f).f n).hom x))) =
    (originalCartierSingletonFunctor C a).map (f.f n)
      (cartierSingletonExtract C a (J.X n)
        (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0)
          (sub_zero n)) ((serreCechComponentProjection R N J n ⟨0, Nat.zero_lt_succ _⟩).hom x)))
  rw [h]
  exact cartierTotalSingleton_natural_transport C a f n _ (sub_zero n) _

/-- The literal component readback; no cohomology-class representative is
chosen by this map. -/
theorem originalCartierTotalSingleton_apply
    (J : CochainComplex (space R N).Modules ℤ) (n : ℤ)
    (x : (serreCechTotal R N J).X n) :
    (originalCartierTotalSingleton C a J).f n x =
      (eqToHom (congrArg (fun k : ℤ => ((serreSheafCechFunctor R N).obj (J.X k)).X 0)
        (sub_zero n))
        ((serreCechComponentProjection R N J n ⟨0, Nat.zero_lt_succ _⟩).hom x)).val {a} := rfl

end ArithCoh.Faltings.RiemannRochConstruction
