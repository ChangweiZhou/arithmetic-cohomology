module
public import RequestProject.RelativeCanonical.SheafTensor
public import RequestProject.ClosedImmersion.OpenRestriction
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Localization

/-! A module-presheaf map which is bijective on every subopen of a cover becomes
an isomorphism after actual sheafification. This is the local criterion needed
for genuine tensor and determinant-line comparisons. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
  {P Q : X.Opensᵒᵖ ⥤ AddCommGrpCat.{0}}

local instance : HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})

/-- Forgetting scalar actions reflects an actual sheaf isomorphism. -/
lemma moduleSheaf_isIso_of_underlying {F G : X.Modules} (f : F ⟶ G)
    [IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map f)] : IsIso f := by
  have hb (W : X.Opensᵒᵖ) : Function.Bijective (f.val.app W) := by
    let e := (asIso ((SheafOfModules.toSheaf X.ringCatSheaf).map f))
    exact ConcreteCategory.bijective_of_isIso
      (((sheafToPresheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat) ⋙
        (evaluation _ _).obj W).map e.hom)
  let e := PresheafOfModules.isoMk
    (fun W => (LinearEquiv.ofBijective (f.val.app W).hom (hb W)).toModuleIso)
    (fun {W W'} h => f.val.naturality h)
  have he : e.hom = f.val := by apply PresheafOfModules.hom_ext; intro W; rfl
  haveI : IsIso f.val := by rw [← he]; infer_instance
  haveI : IsIso ((SheafOfModules.forget X.ringCatSheaf).map f) :=
    inferInstanceAs (IsIso f.val)
  letI : (SheafOfModules.forget X.ringCatSheaf).ReflectsIsomorphisms :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).reflectsIsomorphisms
  exact isIso_of_reflects_iso f (SheafOfModules.forget X.ringCatSheaf)

include hU in
lemma locallyInjective_of_cover (f : P ⟶ Q)
    (hf : ∀ i (W : X.Opens), W ≤ U i → Function.Injective (f.app (op W))) :
    Presheaf.IsLocallyInjective (_root_.Opens.grothendieckTopology X) f where
  equalizerSieve_mem {W} s t h := by
    rw [TopologicalSpace.Opens.mem_grothendieckTopology]
    intro x hx
    have htop : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    refine ⟨W.unop ⊓ U i, homOfLE inf_le_left, ?_, ⟨hx, hi⟩⟩
    apply hf i _ inf_le_right
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

include hU in
lemma locallySurjective_of_cover (f : P ⟶ Q)
    (hf : ∀ i (W : X.Opens), W ≤ U i → Function.Surjective (f.app (op W))) :
    Presheaf.IsLocallySurjective (_root_.Opens.grothendieckTopology X) f where
  imageSieve_mem {W} s := by
    rw [TopologicalSpace.Opens.mem_grothendieckTopology]
    intro x hx
    have htop : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    obtain ⟨t, ht⟩ := hf i (W ⊓ U i) inf_le_right
      (Q.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op s)
    exact ⟨W ⊓ U i, homOfLE inf_le_left, ⟨t, ht⟩, ⟨hx, hi⟩⟩

include hU in
/-- Actual sheafification detects the proved local sectionwise isomorphism. -/
theorem sheafificationMap_isIso_of_cover
    {M N : PresheafOfModules.{0} X.ringCatSheaf.val} (f : M ⟶ N)
    (hf : ∀ i (W : X.Opens), W ≤ U i → Function.Bijective (f.app (op W))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map f) := by
  let J := _root_.Opens.grothendieckTopology X
  let ψ := (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map f
  haveI : Presheaf.IsLocallyInjective J ψ :=
    locallyInjective_of_cover U hU ψ (fun i W h => (hf i W h).1)
  haveI : Presheaf.IsLocallySurjective J ψ :=
    locallySurjective_of_cover U hU ψ (fun i W h => (hf i W h).2)
  haveI : IsIso ((presheafToSheaf J AddCommGrpCat).map ψ) :=
    (J.W_iff ψ).mp (J.W_of_isLocallyBijective ψ)
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map f)) :=
    inferInstanceAs (IsIso ((presheafToSheaf J AddCommGrpCat).map ψ))
  exact moduleSheaf_isIso_of_underlying _

include hU in
/-- A morphism of actual module sheaves is an isomorphism if its local frames are. -/
theorem sheafMap_isIso_of_cover {F G : X.Modules} (f : F ⟶ G)
    (hf : ∀ i (W : X.Opens), W ≤ U i → Function.Bijective (f.val.app (op W))) :
    IsIso f := by
  let J := _root_.Opens.grothendieckTopology X
  let ψ := (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map f.val
  haveI : Presheaf.IsLocallyInjective J ψ :=
    locallyInjective_of_cover U hU ψ (fun i W h => (hf i W h).1)
  haveI : Presheaf.IsLocallySurjective J ψ :=
    locallySurjective_of_cover U hU ψ (fun i W h => (hf i W h).2)
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map f) :=
    (J.W_sheafToPresheaf_map_iff_isIso _).mp (J.W_of_isLocallyBijective ψ)
  exact moduleSheaf_isIso_of_underlying _

end ArithCoh.RelativeCanonical
