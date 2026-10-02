module

public import RequestProject.TwistGeneration.TwistedModule
public import RequestProject.TwistGeneration.CoherentRestriction
public import RequestProject.TwistGeneration.AffineOpenEpimorphisms

/-!
# Coherence and actual finite global generation of the twisted module

The twist inherits actual local presentations from `F`. Compatible coefficient
families become genuine global sections, and their local spanning property
proves an epimorphism from the actual free sheaf. The spanning hypothesis here
is the geometric criterion to be supplied by constructive denominator clearing.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective

local instance twistedGeneration_hasSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance twistedGeneration_hasWeakSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance twistedGeneration_locallyBijective {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance
local instance twistedGeneration_sheafCompose {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := inferInstance

namespace ArithCoh.TwistGeneration

section Coherence
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules) (n : ℤ)

/-- The genuine chart comparison restricts to any smaller open. -/
def twistedModuleRestrictSubopenIso (i : Fin (N + 1))
    {W : (space R N).Opens} (hW : W ≤ standardOpen R N i) :
    (PNTwistedModule R N F n).restrict W.ι ≅ F.restrict W.ι := by
  let g := (space R N).homOfLE hW
  let e (M : (space R N).Modules) :
      (M.restrict (standardOpen R N i).ι).restrict g ≅ M.restrict W.ι :=
    ((Scheme.Modules.restrictFunctorComp g (standardOpen R N i).ι).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (show g ≫ (standardOpen R N i).ι = W.ι by
        simp [g])).app M
  exact (e _).symm ≪≫ (Scheme.Modules.restrictFunctor g).mapIso
    (PNTwistedModule_restrict R N F n i) ≪≫ e F

/-- A presentation for `F` restricts and transports to each intersection with a twist chart. -/
def twistedModuleLocalPresentation (i : Fin (N + 1)) (V : (space R N).Opens)
    (P : SheafOfModules.Presentation (F.restrict V.ι)) :
    SheafOfModules.Presentation
      ((PNTwistedModule R N F n).restrict (standardOpen R N i ⊓ V).ι) :=
  SheafOfModules.Presentation.of_isIso
    (twistedModuleRestrictSubopenIso R N F n i inf_le_left).inv
    (presentationOnSmallerOpen F inf_le_right P)

instance twistedModuleLocalPresentation_isFinite (i : Fin (N + 1))
    (V : (space R N).Opens) (P : SheafOfModules.Presentation (F.restrict V.ι))
    [P.IsFinite] : (twistedModuleLocalPresentation R N F n i V P).IsFinite := by
  dsimp [twistedModuleLocalPresentation]
  infer_instance

/-- The common refinement of a presentation cover and the standard twist charts. -/
def twistedModuleDataOfPresentations {κ : Type} (V : κ → (space R N).Opens)
    (hV : IsOpenCover V) (P : ∀ a, SheafOfModules.Presentation (F.restrict (V a).ι)) :
    SheafOfModules.QuasicoherentData.{0, 0, 0, 0} (PNTwistedModule R N F n) where
  I := Fin (N + 1) × κ
  X ia := standardOpen R N ia.1 ⊓ V ia.2
  coversTop := (TopologicalSpace.Opens.coversTop_iff _).mpr (by
    change (⨆ ia : Fin (N + 1) × κ, standardOpen R N ia.1 ⊓ V ia.2) = ⊤
    apply top_unique
    intro x hx
    have hi : x ∈ ⨆ i, standardOpen R N i := by
      rw [standardOpen_covers R N]
      trivial
    have ha : x ∈ ⨆ a, V a := by
      rw [show (⨆ a, V a) = ⊤ from hV]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hi
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp ha
    exact Opens.mem_iSup.mpr ⟨(i, a), hi, ha⟩)
  presentation ia := Scheme.Modules.presentationOverOfRestrict _ _
    (twistedModuleLocalPresentation R N F n ia.1 (V ia.2) (P ia.2))

instance twistedModuleDataOfPresentations_isFinite {κ : Type}
    (V : κ → (space R N).Opens) (hV : IsOpenCover V)
    (P : ∀ a, SheafOfModules.Presentation (F.restrict (V a).ι))
    [∀ a, (P a).IsFinite] : (twistedModuleDataOfPresentations R N F n V hV P).IsFinitePresentation where
  isFinite_presentation ia := by
    dsimp [twistedModuleDataOfPresentations]
    infer_instance

/-- The actual twist of a quasicoherent module sheaf is quasicoherent. -/
instance PNTwistedModule_isQuasicoherent [F.IsQuasicoherent] :
    (PNTwistedModule R N F n).IsQuasicoherent := by
  obtain ⟨κ, V, P, hV, -⟩ := F.exists_isOpenCover_presentation
  exact (twistedModuleDataOfPresentations R N F n V hV P).isQuasicoherent

/-- The actual twist preserves the finite numbers of local generators and relations. -/
instance PNTwistedModule_isFinitePresentation [F.IsFinitePresentation] :
    (PNTwistedModule R N F n).IsFinitePresentation := by
  obtain ⟨κ, V, P, hV, -, hP⟩ := exists_isOpenCover_finitePresentation F
  haveI (a : κ) : (P a).IsFinite := hP a
  constructor
  exact ⟨twistedModuleDataOfPresentations R N F n V hV P, inferInstance⟩

end Coherence

section GlobalMaps

/-- The canonical unit sheaf, viewed in the scheme's actual module category. -/
def globalGenerationUnit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The canonical free sheaf, viewed in the scheme's actual module category. -/
def globalGenerationFree (X : Scheme.{u}) (A : Type u) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) A

/-- The canonical coproduct injection, in the scheme's actual module category. -/
def globalGenerationFreeι (X : Scheme.{u}) {A : Type u} (a : A) :
    globalGenerationUnit X ⟶ globalGenerationFree X A :=
  SheafOfModules.ιFree a

variable {X : Scheme.{u}} (M : X.Modules)

/-- Multiplication by the restriction of a genuine global section. -/
def globalSectionMapApp (s : Γ(M, ⊤)) (W : X.Opens) :
    Γ(X, W) →ₗ[Γ(X, W)] Γ(M, W) where
  toFun r := r • moduleRes M le_top s
  map_add' r r' := add_smul r r' _
  map_smul' r r' := mul_smul r r' _

/-- An actual global section defines a genuine map from the structure-module sheaf. -/
def unitMapOfGlobalSection (s : Γ(M, ⊤)) :
    globalGenerationUnit X ⟶ M :=
  ⟨{ app := fun W => ModuleCat.ofHom (globalSectionMapApp M s W.unop)
     naturality := fun {W W'} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro r
       change Γ(X, W.unop) at r
       change resO f.unop.le r • moduleRes M (le_top : W'.unop ≤ ⊤) s =
         moduleRes M f.unop.le (r • moduleRes M (le_top : W.unop ≤ ⊤) s)
       simp only [moduleRes_smul, moduleRes_comp] }⟩

@[simp] lemma unitMapOfGlobalSection_app_one (s : Γ(M, ⊤)) (W : X.Opens) :
    (unitMapOfGlobalSection M s).app W (1 : Γ(X, W)) = moduleRes M le_top s := one_smul _ _

variable {A : Type u}
/-- The actual coproduct map determined by a family of actual global sections. -/
def freeMapOfGlobalSections (s : A → Γ(M, ⊤)) :
    globalGenerationFree X A ⟶ M := by
  change (∐ fun _ : A => globalGenerationUnit X) ⟶ M
  exact Sigma.desc (fun a => unitMapOfGlobalSection M (s a))

@[reassoc (attr := simp)] lemma globalGenerationFreeι_desc
    (s : A → Γ(M, ⊤)) (a : A) :
    globalGenerationFreeι X a ≫ freeMapOfGlobalSections M s = unitMapOfGlobalSection M (s a) := by
  change Sigma.ι (fun _ : A => globalGenerationUnit X) a ≫
    Sigma.desc (fun a => unitMapOfGlobalSection M (s a)) = unitMapOfGlobalSection M (s a)
  exact Sigma.ι_desc _ _

/-- A canonical basis vector on any open in the actual free sheaf. -/
def freeSheafFrame (a : A) (W : X.Opens) :
    Γ(globalGenerationFree X A, W) :=
  (globalGenerationFreeι X a).app W (1 : Γ(X, W))

@[simp] lemma freeMapOfGlobalSections_app_frame (s : A → Γ(M, ⊤)) (a : A) (W : X.Opens) :
    (freeMapOfGlobalSections M s).app W (freeSheafFrame (X := X) a W) =
      moduleRes M le_top (s a) := by
  change (globalGenerationFreeι X a ≫ freeMapOfGlobalSections M s).app W (1 : Γ(X, W)) = _
  rw [globalGenerationFreeι_desc]
  exact unitMapOfGlobalSection_app_one M (s a) W

end GlobalMaps

section Generation
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules)
  (m : ℕ) {A : Type} (t : A → ∀ j, Γ(F, standardOpen R N j))
  (ht : ∀ a j k, moduleRes F inf_le_left (t a j) =
    coordinateRatio R N j k ^ m • moduleRes F inf_le_right (t a k))

/-- The genuine free-sheaf map associated to actual compatible twisted global sections. -/
def twistedGlobalGenerationMap :
    globalGenerationFree (space R N) A ⟶ PNTwistedModule R N F (m : ℤ) :=
  freeMapOfGlobalSections _ (fun a => twistedModuleGlobalOfCompatible R N F m (t a) (ht a))

/-- Its basis vectors have exactly the given chart coefficients. -/
@[simp] lemma twistedGlobalGenerationMap_app_frame (a : A) (i : Fin (N + 1)) :
    twistedModuleChartSections R N F (m : ℤ) i le_rfl
      ((twistedGlobalGenerationMap R N F m t ht).app (standardOpen R N i)
        (freeSheafFrame (X := space R N) a (standardOpen R N i))) = t a i := by
  rw [twistedGlobalGenerationMap, freeMapOfGlobalSections_app_frame]
  exact twistedModuleGlobalOfCompatible_coordinate R N F m (t a) (ht a) i

/-- Spanning of the actual coefficient sections proves surjectivity on chart sections. -/
theorem twistedGlobalGenerationMap_app_surjective (i : Fin (N + 1))
    (hspan : Submodule.span Γ(space R N, standardOpen R N i)
      (Set.range fun a => t a i) = ⊤) :
    Function.Surjective ((twistedGlobalGenerationMap R N F m t ht).app (standardOpen R N i)) := by
  let e := twistedModuleChartSections R N F (m : ℤ) i le_rfl
  let ψ : Γ(globalGenerationFree (space R N) A, standardOpen R N i)
      →ₗ[Γ(space R N, standardOpen R N i)] Γ(F, standardOpen R N i) :=
    e.toLinearMap.comp
      ((twistedGlobalGenerationMap R N F m t ht).val.app (op (standardOpen R N i))).hom
  have hle : Submodule.span Γ(space R N, standardOpen R N i)
      (Set.range fun a => t a i) ≤ LinearMap.range ψ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨freeSheafFrame (X := space R N) a (standardOpen R N i),
      twistedGlobalGenerationMap_app_frame R N F m t ht a i⟩
  have htop : LinearMap.range ψ = ⊤ := top_unique (hspan ▸ hle)
  intro z
  have hz : e z ∈ LinearMap.range ψ := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := hz
  exact ⟨x, e.injective hx⟩

/-- Finite compatible coefficient families spanning every chart produce the
actual epimorphism `O^A ⟶ F(m)`, using the affine-open sheaf criterion. -/
theorem twistedGlobalGenerationMap_epi [F.IsQuasicoherent] [Finite A]
    (hspan : ∀ i, Submodule.span Γ(space R N, standardOpen R N i)
      (Set.range fun a => t a i) = ⊤) :
    Epi (twistedGlobalGenerationMap R N F m t ht) := by
  haveI : (globalGenerationFree (space R N) A).IsQuasicoherent :=
    (SheafOfModules.presentationFree (R := (space R N).ringCatSheaf) A).isQuasicoherent
  exact epi_of_affine_cover_sections (standardOpen R N) (standardOpen_isAffine R N)
    (standardOpen_covers R N) (twistedGlobalGenerationMap R N F m t ht)
    (fun i => twistedGlobalGenerationMap_app_surjective R N F m t ht i (hspan i))

end Generation
end ArithCoh.TwistGeneration
