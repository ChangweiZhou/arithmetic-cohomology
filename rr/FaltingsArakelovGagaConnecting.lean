import FaltingsArakelovAdmissibleOmegaGaga
import RequestProject.SheafCohomology.ContinuousPullbackMapNaturality
import RequestProject.BaseLinear.ExtClassNaturalityCore
import RequestProject.Curves.H1CokerCore


/-! # Algebraic half of `ArakelovGagaH1UnitSurjective`: connecting maps and their naturality

* `CategoryTheory.Abelian.Ext.mapExactFunctor_extClass` (generic): an exact functor carries
  the extension class of a short exact sequence to that of the image sequence (ported, in
  general form, from the private `ModuleCat` version in
  RequestProject/SerreLambda/EquationYonedaBaseChange.lean).
* `ArithCoh.SheafCoh.continuousSheafCohomologyMap_connecting` (generic): the cross-site
  cohomology map induced by a morphism `S ⟶ f_* S'` of short exact sequences commutes with the
  connecting maps, in every degree and on every open.
* On `X_σ`: `ComplexFibreGagaConnectingData` packages an algebraic short exact sequence
  `0 → L → F₂ → F₃ → 0`, an analytic one `0 → L^an → G₂ → G₃ → 0`, and a morphism of the first
  to the pushforward of the second whose first component is the actual section evaluation.
  `ComplexFibreGagaConnectingData.map_δ` is the naturality
  `comparison₁ ∘ δ_alg = δ_an ∘ comparison₀(F₃ → G₃)` for the actual
  `complexFibreGlobalAlgebraicAnalyticCohomologyMap`.
* Criteria: `surjective_of_connecting` (the composite `H⁰_alg(F₃) → H⁰_an(G₃) → H¹_an(L)` is
  onto ⇒ the `H¹` comparison is onto) and `surjective_of_acyclic` (`H¹_an(G₂) = 0` and the
  degree-zero comparison `F₃ → G₃` onto ⇒ the `H¹` comparison is onto).
* For `L = O`: `arakelovGagaH1UnitSurjective_of_connecting` and
  `arakelovGagaH1UnitFinrank_of_serre_connecting`.

For `0 → O → O(D) → O(D)/O → 0` the expected inputs are: (i) analytic Mittag-Leffler,
`H¹_an(O^an(D)) = 0` for `deg D` large (or a Dolbeault form of it); (ii) principal parts are
algebraic, i.e. `H⁰_alg(O(D)/O) → H⁰_an(O^an(D)/O^an)` is onto (a local, skyscraper statement).
The sheaves `O(D)`, `O^an(D)` and their quotients are not constructed here.
-/
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory CategoryTheory.Pretriangulated

namespace CategoryTheory.Abelian.Ext

universe w w' v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- An exact functor carries the extension class of a short exact sequence to the extension
class of the image sequence. -/
theorem mapExactFunctor_extClass {T : ShortComplex C} (hT : T.ShortExact) :
    hT.extClass.mapExactFunctor F = (hT.map_of_exact F).extClass := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  let G := F.mapDerivedCategory
  let e := F.mapDerivedCategorySingleFunctor 0
  let U := G.mapTriangle.obj hT.singleTriangle
  have hU : U ∈ distTriang (DerivedCategory D) :=
    G.map_distinguished _ hT.singleTriangle_distinguished
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism U
    (hT.map_of_exact F).singleTriangle hU
    (hT.map_of_exact F).singleTriangle_distinguished
    (e.hom.app T.X₁) (e.hom.app T.X₂) (by
      exact e.hom.naturality T.f)
  let c' : U.obj₃ ⟶ (hT.map_of_exact F).singleTriangle.obj₃ := e.hom.app T.X₃
  have hc : c = c' := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ U hU (c - c') (by
      rw [Preadditive.comp_sub, hc₁]
      exact sub_eq_zero.mpr (e.hom.naturality T.g).symm)
    rw [hg]
    have hgzero : g = 0 := by
      let e₁ : U.obj₁ ≅ (singleFunctor D 0).obj (F.obj T.X₁) := e.app T.X₁
      haveI : TStructure.t.IsLE U.obj₁ 0 :=
        TStructure.t.isLE_of_iso e₁.symm 0
      haveI : TStructure.t.IsLE (U.obj₁⟦(1 : ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      haveI : TStructure.t.IsGE (hT.map_of_exact F).singleTriangle.obj₃ 0 := by
        change TStructure.t.IsGE ((singleFunctor D 0).obj (F.obj T.X₃)) 0
        infer_instance
      exact TStructure.t.zero g (-1) 0
    rw [hgzero, Limits.comp_zero]
  rw [hc] at hc₂
  apply Ext.homEquiv.injective
  change (hT.extClass.mapExactFunctor F).hom = (hT.map_of_exact F).extClass.hom
  simp only [Ext.mapExactFunctor_hom, ShortComplex.ShortExact.extClass_hom]
  change e.inv.app T.X₃ ≫ U.mor₃ ≫ (e.hom.app T.X₁)⟦(1 : ℤ)⟧' =
    (hT.map_of_exact F).singleδ
  rw [hc₂]
  simp [c']

end CategoryTheory.Abelian.Ext

namespace ArithCoh.SheafCoh

open TopologicalSpace Opposite

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

/-- **The cross-site cohomology map commutes with connecting maps.** For a short exact sequence
`S` on `Y`, a short exact sequence `S'` on `X` and a morphism `S ⟶ f_* S'`, the comparison of
`δ_S x` is `δ_{S'}` of the comparison of `x`. -/
theorem continuousSheafCohomologyMap_connecting
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)} (hS : S.ShortExact)
    {S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)} (hS' : S'.ShortExact)
    (φ₁ : S.X₁ ⟶ (continuousSheafPushforward f).obj S'.X₁)
    (φ₂ : S.X₂ ⟶ (continuousSheafPushforward f).obj S'.X₂)
    (φ₃ : S.X₃ ⟶ (continuousSheafPushforward f).obj S'.X₃)
    (h₁₂ : S.f ≫ φ₂ = φ₁ ≫ (continuousSheafPushforward f).map S'.f)
    (h₂₃ : S.g ≫ φ₃ = φ₂ ≫ (continuousSheafPushforward f).map S'.g)
    {q n : ℕ} (hn : q + 1 = n) (U : Opens Y) (x : S.X₃.H' q U) :
    continuousSheafCohomologyMap f S.X₁ S'.X₁ φ₁ n U (x.comp hS.extClass hn) =
      (continuousSheafCohomologyMap f S.X₃ S'.X₃ φ₃ q U x).comp hS'.extClass hn := by
  let A := continuousSheafAdjunction f
  let F := continuousSheafPullback f
  have c₁₂ : F.map S.f ≫ (A.homEquiv _ _).symm φ₂ = (A.homEquiv _ _).symm φ₁ ≫ S'.f :=
    A.homEquiv_naturality_right_square S.f φ₂ φ₁ S'.f h₁₂
  have c₂₃ : F.map S.g ≫ (A.homEquiv _ _).symm φ₃ = (A.homEquiv _ _).symm φ₂ ≫ S'.g :=
    A.homEquiv_naturality_right_square S.g φ₃ φ₂ S'.g h₂₃
  let Ψ : S.map F ⟶ S' :=
    { τ₁ := (A.homEquiv _ _).symm φ₁
      τ₂ := (A.homEquiv _ _).symm φ₂
      τ₃ := (A.homEquiv _ _).symm φ₃
      comm₁₂ := c₁₂.symm
      comm₂₃ := c₂₃.symm }
  have hSF := hS.map_of_exact F
  have hnat := extClass_naturality hSF hS' Ψ
  change ((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      ((x.comp hS.extClass hn).mapExactFunctor F) (zero_add n)).comp
        (Ext.mk₀ ((A.homEquiv _ _).symm φ₁)) (add_zero n) =
    (((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      (x.mapExactFunctor F) (zero_add q)).comp
        (Ext.mk₀ ((A.homEquiv _ _).symm φ₃)) (add_zero q)).comp hS'.extClass hn
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass F hS]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  change _ = (((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      (x.mapExactFunctor F) (zero_add q)).comp
        (Ext.mk₀ Ψ.τ₃) (add_zero q)).comp hS'.extClass hn
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc _ _ _ (zero_add q) hn (by omega),
    Ext.comp_assoc_of_second_deg_zero, ← hnat]

end ArithCoh.SheafCoh

namespace ArithCoh.Archimedean

open AlgebraicGeometry TopologicalSpace Opposite ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance gagaConnectingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local notation "Alg" => Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat
local notation "An" => Sheaf (Opens.grothendieckTopology (TopCat.of (ComplexRationalPoint C σ)))
  AddCommGrpCat
local notation "f∗" => continuousSheafPushforward (complexFibreAnalytificationMap C σ)

/-- A short exact sequence of algebraic abelian sheaves on `X_σ` starting with `L`, an analytic
one starting with the holomorphic sheaf of `L`, and a morphism from the first to the
pushforward of the second whose first component is the actual section evaluation. -/
structure ComplexFibreGagaConnectingData where
  F₂ : Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat
  F₃ : Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat
  ι : modAb (complexLine C σ L) ⟶ F₂
  π : F₂ ⟶ F₃
  w : ι ≫ π = 0
  exact : (ShortComplex.mk ι π w).ShortExact
  G₂ : Sheaf (Opens.grothendieckTopology (TopCat.of (ComplexRationalPoint C σ))) AddCommGrpCat
  G₃ : Sheaf (Opens.grothendieckTopology (TopCat.of (ComplexRationalPoint C σ))) AddCommGrpCat
  ι' : complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L ⟶ G₂
  π' : G₂ ⟶ G₃
  w' : ι' ≫ π' = 0
  exact' : (ShortComplex.mk ι' π' w').ShortExact
  φ₂ : F₂ ⟶ (continuousSheafPushforward (complexFibreAnalytificationMap C σ)).obj G₂
  φ₃ : F₃ ⟶ (continuousSheafPushforward (complexFibreAnalytificationMap C σ)).obj G₃
  comm₁₂ : ι ≫ φ₂ = complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L ≫
    (continuousSheafPushforward (complexFibreAnalytificationMap C σ)).map ι'
  comm₂₃ : π ≫ φ₃ = φ₂ ≫ (continuousSheafPushforward (complexFibreAnalytificationMap C σ)).map π'

variable {C σ hSmooth L}

/-- The comparison map on the third terms, in every degree. -/
def ComplexFibreGagaConnectingData.map₃ (D : ComplexFibreGagaConnectingData C σ hSmooth L)
    (q : ℕ) : D.F₃.H' q ⊤ →+ D.G₃.H' q ⊤ :=
  continuousSheafCohomologyMap (complexFibreAnalytificationMap C σ) D.F₃ D.G₃ D.φ₃ q ⊤

/-- The algebraic connecting map `H⁰(F₃) → H¹(L)`. -/
def ComplexFibreGagaConnectingData.δ (D : ComplexFibreGagaConnectingData C σ hSmooth L) :
    D.F₃.H' 0 ⊤ →+ (modAb (complexLine C σ L)).H' 1 ⊤ where
  toFun x := x.comp D.exact.extClass (zero_add 1)
  map_zero' := Abelian.Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Abelian.Ext.add_comp _ _ _ _

/-- The analytic connecting map `H⁰(G₃) → H¹(L^an)`. -/
def ComplexFibreGagaConnectingData.δ' (D : ComplexFibreGagaConnectingData C σ hSmooth L) :
    D.G₃.H' 0 ⊤ →+ (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ where
  toFun x := x.comp D.exact'.extClass (zero_add 1)
  map_zero' := Abelian.Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Abelian.Ext.add_comp _ _ _ _

/-- **Naturality of the GAGA comparison with the connecting maps.** -/
theorem ComplexFibreGagaConnectingData.map_δ (D : ComplexFibreGagaConnectingData C σ hSmooth L)
    (x : D.F₃.H' 0 ⊤) :
    complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1 (D.δ x) = D.δ' (D.map₃ 0 x) :=
  continuousSheafCohomologyMap_connecting (complexFibreAnalytificationMap C σ) D.exact D.exact'
    (complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L) D.φ₂ D.φ₃ D.comm₁₂ D.comm₂₃
    (zero_add 1) ⊤ x

/-- Surjectivity of `H¹(L) → H¹(L^an)` from the connecting maps: the composite
`H⁰_alg(F₃) → H⁰_an(G₃) → H¹_an(L)` is onto. -/
theorem ComplexFibreGagaConnectingData.surjective_of_connecting
    (D : ComplexFibreGagaConnectingData C σ hSmooth L)
    (h : Function.Surjective (D.δ'.comp (D.map₃ 0))) :
    Function.Surjective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1) := by
  intro z
  obtain ⟨y, rfl⟩ := h z
  exact ⟨D.δ y, D.map_δ y⟩

/-- The analytic connecting map is onto when the middle analytic sheaf has no `H¹`. -/
theorem ComplexFibreGagaConnectingData.δ'_surjective
    (D : ComplexFibreGagaConnectingData C σ hSmooth L) (h : Subsingleton (D.G₂.H' 1 ⊤)) :
    Function.Surjective D.δ' := by
  intro z
  have h0 : z.comp (Abelian.Ext.mk₀ D.ι') (add_zero 1) = 0 := @Subsingleton.elim _ h _ _
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ _ D.exact' z h0 (zero_add 1)
  exact ⟨x₃, hx₃⟩

/-- **The two-step criterion.** `H¹(L) → H¹(L^an)` is onto if (i) the middle analytic sheaf is
`H¹`-acyclic and (ii) the comparison is onto on global sections of the third terms. -/
theorem ComplexFibreGagaConnectingData.surjective_of_acyclic
    (D : ComplexFibreGagaConnectingData C σ hSmooth L) (hG₂ : Subsingleton (D.G₂.H' 1 ⊤))
    (h₃ : Function.Surjective (D.map₃ 0)) :
    Function.Surjective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1) :=
  D.surjective_of_connecting ((D.δ'_surjective hG₂).comp h₃)

end ArithCoh.Archimedean

namespace ArithCoh.Faltings.RiemannRochConstruction

open AlgebraicGeometry ArithCoh.Archimedean ArithCoh.Curves ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- `ArakelovGagaH1UnitSurjective` from connecting data whose analytic connecting composite is
onto. -/
theorem arakelovGagaH1UnitSurjective_of_connecting
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (h : Function.Surjective (D.δ'.comp (D.map₃ 0))) : ArakelovGagaH1UnitSurjective C σ hSmooth :=
  D.surjective_of_connecting h

/-- `ArakelovGagaH1UnitFinrank` from algebraic Serre duality and connecting data with an
`H¹`-acyclic analytic middle term and onto degree-zero comparison on the quotients. -/
theorem arakelovGagaH1UnitFinrank_of_serre_connecting (hS : ArakelovAlgebraicSerreDualityRank C σ)
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hG₂ : Subsingleton (D.G₂.H' 1 ⊤)) (h₃ : Function.Surjective (D.map₃ 0)) :
    ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_surjective C σ hSmooth hS (D.surjective_of_acyclic hG₂ h₃)

end ArithCoh.Faltings.RiemannRochConstruction
