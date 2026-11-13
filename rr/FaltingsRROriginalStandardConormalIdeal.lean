import FaltingsRROriginalIdealAffinePullbackComposition
import RequestProject.Archimedean.ComplexFibreConormalDifferentialSquare

/-! SOURCE ONLY / UNCOMPILED. The prefix of the existing original conormal
comparison is the pullback of the SAME original ideal, followed by its
prescribed affine presentation. This merely exposes the existing factors. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreConormalChartComparison
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialSquare
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem originalPullbackComp_congr_left_hom
    {X Y Z : Scheme.{0}} {p p' : X ⟶ Y} (h : p = p')
    (q : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ((Scheme.Modules.pullback q).obj M) ≫
      (Scheme.Modules.pullbackComp p' q).hom.app M =
    (Scheme.Modules.pullbackComp p q).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun t => t ≫ q) h)).hom.app M := by
  subst p'
  simp [Scheme.Modules.pullbackCongr]

private theorem originalPullbackCongr_trans
    {X Y : Scheme.{0}} {p q r : X ⟶ Y} (h : p = q) (h' : q = r)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M ≫
      (Scheme.Modules.pullbackCongr h').hom.app M =
      (Scheme.Modules.pullbackCongr (h.trans h')).hom.app M := by
  subst q
  subst r
  simp [Scheme.Modules.pullbackCongr]

/-- The prefix coherence over abstract scheme morphisms: two composite
comparisons and their congruences agree. -/
private theorem originalPullbackPrefix_coherence
    {S T W V : Scheme.{0}} (x : S ⟶ W) (a : S ⟶ T) (b : T ⟶ W) (e : W ⟶ V)
    (m : T ⟶ V) (d : S ⟶ V) (hc : x = a ≫ b) (he : b ≫ e = m) (ht : a ≫ m = d)
    (hsq : x ≫ e = d) (M : V.Modules) :
    (Scheme.Modules.pullbackCongr hc).hom.app ((Scheme.Modules.pullback e).obj M) ≫
      (Scheme.Modules.pullbackComp a b).inv.app ((Scheme.Modules.pullback e).obj M) ≫
      (Scheme.Modules.pullback a).map
        ((Scheme.Modules.pullbackComp b e).hom.app M ≫
          (Scheme.Modules.pullbackCongr he).hom.app M) ≫
      (Scheme.Modules.pullbackComp a m).hom.app M ≫
      (Scheme.Modules.pullbackCongr ht).hom.app M =
    (Scheme.Modules.pullbackComp x e).hom.app M ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app M := by
  subst hc
  subst he
  subst ht
  have hid : (Scheme.Modules.pullbackCongr hsq).hom.app M = 𝟙 _ := rfl
  rw [hid, Category.comp_id]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rw [← originalPullbackComp_assoc a b e M, Iso.inv_hom_id_app_assoc]

/-- The same coherence, split and right-whiskered, so that a concrete instance
can be found by rewriting with every proof argument unified from the goal. -/
private theorem originalPullbackPrefix_coherence_assoc
    {S T W V : Scheme.{0}} (x : S ⟶ W) (a : S ⟶ T) (b : T ⟶ W) (e : W ⟶ V)
    (m : T ⟶ V) (d : S ⟶ V) (hc : x = a ≫ b) (he : b ≫ e = m) (ht : a ≫ m = d)
    (hsq : x ≫ e = d) (M : V.Modules) {Z : S.Modules}
    (h : (Scheme.Modules.pullback d).obj M ⟶ Z) :
    (Scheme.Modules.pullbackCongr hc).hom.app ((Scheme.Modules.pullback e).obj M) ≫
      (Scheme.Modules.pullbackComp a b).inv.app ((Scheme.Modules.pullback e).obj M) ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b e).hom.app M) ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr he).hom.app M) ≫
      (Scheme.Modules.pullbackComp a m).hom.app M ≫
      (Scheme.Modules.pullbackCongr ht).hom.app M ≫ h =
    (Scheme.Modules.pullbackComp x e).hom.app M ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app M ≫ h := by
  have hp := originalPullbackPrefix_coherence x a b e m d hc he ht hsq M
  rw [CategoryTheory.Functor.map_comp] at hp
  simp only [Category.assoc] at hp
  rw [reassoc_of% hp]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1))
local notation "U" => standardOpen (𝓞 K) C.dimension i
local notation "hU" => standardOpen_isAffine (𝓞 K) C.dimension i
local notation "I" => immersionIdealSheaf C.embedding
local notation "g₀" => (C.curveStandardOpen_isAffine i).fromSpec
local notation "gσ" => (complexFibreCurveChart_isAffineOpen C σ i).fromSpec
local notation "c" => (complexFibreι C σ).app (C.curveStandardOpen i)
local notation "q" => C.embedding.app U
local notation "δ" => q ≫ c
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (I).IsQuasicoherent := originalClosedImmersionIdeal_isQuasicoherent C.embedding

private theorem originalStandardConormalIdeal_curveSquare :
    gσ ≫ complexFibreι C σ = Spec.map c ≫ g₀ := by
  simpa only [complexFibreCurveChartOpen, Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec (complexFibreι C σ)
      (C.curveStandardOpen_isAffine i)
      (complexFibreCurveChart_isAffineOpen C σ i) le_rfl).symm

private theorem originalStandardConormalIdeal_embeddingSquare :
    g₀ ≫ C.embedding = Spec.map q ≫ (hU).fromSpec := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec C.embedding hU
      ((hU).preimage C.embedding) le_rfl).symm

/-- The genuine original arithmetic-to-complex chart factorization. -/
theorem originalStandardConormalIdeal_square :
    (gσ ≫ complexFibreι C σ) ≫ C.embedding = Spec.map δ ≫ (hU).fromSpec := by
  rw [originalStandardConormalIdeal_curveSquare, Category.assoc,
    originalStandardConormalIdeal_embeddingSquare, Spec.map_comp, Category.assoc]

/-- Prefix landing in the direct pullback of the original ideal. -/
def originalStandardConormalIdealPrefix :
    (complexLine C σ (immersionConormalSheaf C.embedding)).restrict gσ ≅
      (Scheme.Modules.pullback (Spec.map δ ≫ (hU).fromSpec)).obj I :=
  (Scheme.Modules.restrictFunctorIsoPullback gσ).app
      (complexLine C σ (immersionConormalSheaf C.embedding)) ≪≫
    (Scheme.Modules.pullbackComp gσ (complexFibreι C σ)).app
      (immersionConormalSheaf C.embedding) ≪≫
    (Scheme.Modules.pullbackComp (gσ ≫ complexFibreι C σ) C.embedding).app I ≪≫
    (Scheme.Modules.pullbackCongr (originalStandardConormalIdeal_square C σ i)).app I

set_option maxHeartbeats 2000000 in
/-- Same original prefix, with the scalar-extension association made explicit.
No module comparison or equation normalization is an input. -/
theorem originalStandardConormalTensorIso_ideal :
    (originalStandardConormalTensorIso C σ i).hom =
      (originalStandardConormalIdealPrefix C σ i).hom ≫
        (originalIdealAffinePullbackIso C.embedding U hU δ).hom ≫
        (tilde.functor _).map
          ((ModuleCat.extendScalarsComp (q).hom (c).hom).hom.app (originalIdealModule C i)) := by
  have hcomp := originalIdealAffinePullbackIso_comp C.embedding U hU q c
  dsimp only [originalStandardConormalTensorIso, complexLineChartRestrictionIso,
    originalConormalAffineIso, originalClosedConormalAffineTensorIso,
    originalConormalAffineTensorIso, originalStandardConormalIdealPrefix,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Iso.app_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫
    (Scheme.Modules.pullback (Spec.map c)).map
      ((Scheme.Modules.pullbackComp g₀ C.embedding).hom.app I ≫
        (Scheme.Modules.pullbackCongr _).hom.app I ≫
        (originalIdealAffinePullbackIso C.embedding U hU q).hom) ≫
      (affineTildePullbackIso c).hom.app
        ((ModuleCat.extendScalars (q).hom).obj
          (ModuleCat.of Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U)
            (RingHom.ker (C.embedding.app U).hom))) = _
  simp only [Functor.map_comp, Category.assoc]
  rw [hcomp]
  unfold immersionConormalSheaf
  try simp only [Category.assoc]
  rw [originalPullbackPrefix_coherence_assoc (gσ ≫ complexFibreι C σ) (Spec.map c) g₀
    C.embedding (Spec.map q ≫ (hU).fromSpec) (Spec.map δ ≫ (hU).fromSpec) _ _ _
    (originalStandardConormalIdeal_square C σ i) I]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
