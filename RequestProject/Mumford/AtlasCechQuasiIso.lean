module

public import RequestProject.Mumford.AtlasCechTotal
public import RequestProject.Mumford.FiniteBicomplexQuasiIso

/-! The original atlas total preserves quasi-isomorphisms evaluated on its
actual intersections. Evaluation is not assumed exact on arbitrary sheaves. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
  ArithCoh.PNSerre ArithCoh.SerreLambda

namespace ArithCoh.Mumford.AtlasCechQuasiIso
open AtlasCechTotal

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (U : FiniteAffineCover X)
  [LinearOrder U.ι] [Fintype U.ι]

/-- One original natural-degree atlas row, with its actual sheaf maps. -/
def rowFunctor (p : ℕ) : X.Modules ⥤ ModuleCat R :=
  atlasFunctor f U ⋙ HomologicalComplex.eval (ModuleCat R) (.up ℕ) p

instance (p : ℕ) : (rowFunctor f U p).Additive := by
  dsimp only [rowFunctor]
  infer_instance

abbrev row (J : CochainComplex X.Modules ℤ) (p : ℕ) :=
  ((rowFunctor f U p).mapHomologicalComplex (.up ℤ)).obj J

abbrev rowMap {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J') (p : ℕ) :=
  ((rowFunctor f U p).mapHomologicalComplex (.up ℤ)).map h

/-- Exactness is obtained by actual section lifts on the original intersections. -/
theorem row_acyclic_of_sections (J : CochainComplex X.Modules ℤ) (p : ℕ)
    (hsections : ∀ I : Finset U.ι, I.Nonempty → ∀ k : ℤ,
      ∀ x : Γ(J.X k, (stdSys ⊤ U.U).O I),
      (J.d k (k + 1)).app ((stdSys ⊤ U.U).O I) x = 0 →
      ∃ y : Γ(J.X (k - 1), (stdSys ⊤ U.U).O I),
        (J.d (k - 1) k).app ((stdSys ⊤ U.U).O I) y = x) :
    (row f U J p).Acyclic := by
  classical
  intro k
  rw [(row f U J p).exactAt_iff' (k - 1) k (k + 1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x hx
  let S := baseCechSystem (baseAction (baseHom f) (J.X (k - 1))) (stdSys ⊤ U.U)
  let T := baseCechSystem (baseAction (baseHom f) (J.X k)) (stdSys ⊤ U.U)
  have hlift : ∀ I : {I : Finset U.ι // I.card = p + 1},
      ∃ y : S.M I.val, (J.d (k - 1) k).app ((stdSys ⊤ U.U).O I.val) y = x.val I.val := by
    intro I
    apply hsections I.val
    · apply Finset.card_pos.mp
      rw [I.property]
      omega
    · exact congrFun (congrArg Subtype.val hx) I.val
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (p + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (p + 1)).injective
  funext I
  change (J.d (k - 1) k).app ((stdSys ⊤ U.U).O I.val) (c.val I.val) = x.val I.val
  have hc : c.val I.val = y I :=
    congrFun ((concentratedCochainsEquiv S (p + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

local instance (V : X.Opens) : Functor.Additive (C := X.Modules)
    (SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)) where
  map_add := rfl
local instance (V : X.Opens) :
    (SheafOfModules.evaluation.{0} X.ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- The genuine evaluated maps imply quasi-isomorphisms in every atlas row. -/
theorem rowMap_quasiIso_of_evaluation
    {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J') (p : ℕ)
    (heval : ∀ I : Finset U.ι, I.Nonempty → QuasiIso
      (((SheafOfModules.evaluation.{0} X.ringCatSheaf (op ((stdSys ⊤ U.U).O I))).mapHomologicalComplex (.up ℤ)).map h)) : QuasiIso (rowMap f U h p) := by
  apply (serreMappingCone_acyclic_iff_quasiIso _).1
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso h (rowFunctor f U p)
  have hrow : (row f U (CochainComplex.mappingCone h) p).Acyclic := by
    apply row_acyclic_of_sections f U
    intro I hI k x hx
    let E := SheafOfModules.evaluation.{0} X.ringCatSheaf (op ((stdSys ⊤ U.U).O I))
    have hk := serreMappedCone_acyclic_of_quasiIso E h (heval I hI) k
    rw [(((E.mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.mappingCone h))).exactAt_iff'
        (k - 1) k (k + 1) (by simp) (by simp)] at hk
    exact (ShortComplex.moduleCat_exact_iff _).1 hk x hx
  intro k
  exact (quasiIsoAt_iff_exactAt e.hom k (hrow k)).1 (by infer_instance)

/-- The actual finite atlas bound gives the genuine total comparison. -/
def rowExtensionIso (J : CochainComplex X.Modules ℤ) (p : ℕ) :
    (((atlasBicomplexFunctor f U).obj J).X (p : ℤ)) ≅ row f U J p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => ((atlasFunctor f U).obj (J.X m)).extendXIso
      ComplexShape.embeddingUpNat rfl)
    (fun m n _ => by
      symm
      change (HomologicalComplex.extendMap ((atlasFunctor f U).map (J.d m n))
        ComplexShape.embeddingUpNat).f (p : ℤ) ≫ _ = _
      rw [HomologicalComplex.extendMap_f _ _ (show
        ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)]
      simp [rowFunctor])

theorem rowExtensionIso_naturality
    {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J') (p : ℕ) :
    (((atlasBicomplexFunctor f U).map h).f (p : ℤ)) ≫
      (rowExtensionIso f U J' p).hom =
    (rowExtensionIso f U J p).hom ≫ rowMap f U h p := by
  apply HomologicalComplex.Hom.ext
  funext m
  change (HomologicalComplex.extendMap ((atlasFunctor f U).map (h.f m))
    ComplexShape.embeddingUpNat).f (p : ℤ) ≫ _ = _
  rw [HomologicalComplex.extendMap_f _ _ (show
    ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)]
  simp [rowExtensionIso, rowMap, rowFunctor]

/-- The actual finite atlas bound gives the genuine total comparison. -/
theorem atlasTotalMap_quasiIso_of_rows
    {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J')
    (hrows : ∀ p : Fin (Fintype.card U.ι + 1),
      QuasiIso (((atlasBicomplexFunctor f U).map h).f (p : ℤ))) :
    QuasiIso (atlasTotalMap f U h) :=
  FiniteBicomplexQuasiIso.totalMap_quasiIso_of_rows
    ((atlasBicomplexFunctor f U).map h)
    (atlasBicomplex_isZero f U J) (atlasBicomplex_isZero f U J') hrows

/-- Actual evaluation on the affine intersections suffices for the original
total map; all degrees of both sheaf complexes are retained. -/
theorem atlasTotalMap_quasiIso_of_evaluation
    {J J' : CochainComplex X.Modules ℤ} (h : J ⟶ J')
    (heval : ∀ I : Finset U.ι, I.Nonempty → QuasiIso
      (((SheafOfModules.evaluation.{0} X.ringCatSheaf
        (op ((stdSys ⊤ U.U).O I))).mapHomologicalComplex (.up ℤ)).map h)) :
    QuasiIso (atlasTotalMap f U h) := by
  apply atlasTotalMap_quasiIso_of_rows f U h
  intro p
  haveI := rowMap_quasiIso_of_evaluation f U h p.val heval
  exact (quasiIso_iff_of_arrow_mk_iso _ (rowMap f U h p.val)
    (Arrow.isoMk (rowExtensionIso f U J p.val) (rowExtensionIso f U J' p.val)
      (rowExtensionIso_naturality f U h p.val).symm)).2 inferInstance

end ArithCoh.Mumford.AtlasCechQuasiIso
