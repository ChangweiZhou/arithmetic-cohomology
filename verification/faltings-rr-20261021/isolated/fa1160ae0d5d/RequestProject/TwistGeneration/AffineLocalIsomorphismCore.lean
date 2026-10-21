module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.RelativeCanonical.LocalIsomorphismCore
public import Mathlib.AlgebraicGeometry.AffineScheme


/-! An actual module-sheaf morphism is an isomorphism when its sections are
bijective on nonempty affine subopens of a genuine open cover. Every point has
such a neighbourhood, so no condition on sections of the empty open is needed. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) (hU : (⨆ i, U i) = ⊤)
  {P Q : X.Opensᵒᵖ ⥤ AddCommGrpCat.{0}}

local instance : HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})

include hU in
lemma locallyInjective_of_nonempty_affine_cover (f : P ⟶ Q)
    (hf : ∀ i (W : X.Opens), IsAffineOpen W → Nonempty W → W ≤ U i →
      Function.Injective (f.app (op W))) :
    Presheaf.IsLocallyInjective (_root_.Opens.grothendieckTopology X) f where
  equalizerSieve_mem {W} s t h := by
    intro x hx
    have htop : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    obtain ⟨V, hV, hxV, hVle⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W.unop ⊓ U i from ⟨hx, hi⟩)
    have hVW : V ≤ W.unop := le_trans hVle inf_le_left
    have hVi : V ≤ U i := le_trans hVle inf_le_right
    refine ⟨V, homOfLE hVW, ?_, hxV⟩
    apply hf i V hV ⟨⟨x, hxV⟩⟩ hVi
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

include hU in
lemma locallySurjective_of_nonempty_affine_cover (f : P ⟶ Q)
    (hf : ∀ i (W : X.Opens), IsAffineOpen W → Nonempty W → W ≤ U i →
      Function.Surjective (f.app (op W))) :
    Presheaf.IsLocallySurjective (_root_.Opens.grothendieckTopology X) f where
  imageSieve_mem {W} s := by
    intro x hx
    have htop : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    obtain ⟨V, hV, hxV, hVle⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W ⊓ U i from ⟨hx, hi⟩)
    have hVW : V ≤ W := le_trans hVle inf_le_left
    have hVi : V ≤ U i := le_trans hVle inf_le_right
    obtain ⟨t, ht⟩ := hf i V hV ⟨⟨x, hxV⟩⟩ hVi (Q.map (homOfLE hVW).op s)
    exact ⟨V, homOfLE hVW, ⟨t, ht⟩, hxV⟩

include hU in
/-- A sectionwise isomorphism on actual nonempty affine neighbourhoods detects
an isomorphism of the original module sheaves. -/
theorem sheafMap_isIso_of_nonempty_affine_cover {F G : X.Modules} (f : F ⟶ G)
    (hf : ∀ i (W : X.Opens), IsAffineOpen W → Nonempty W → W ≤ U i →
      Function.Bijective (f.val.app (op W))) : IsIso f := by
  let J := _root_.Opens.grothendieckTopology X
  let ψ := (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map f.val
  haveI : Presheaf.IsLocallyInjective J ψ :=
    locallyInjective_of_nonempty_affine_cover U hU ψ (fun i W hW hn h => (hf i W hW hn h).1)
  haveI : Presheaf.IsLocallySurjective J ψ :=
    locallySurjective_of_nonempty_affine_cover U hU ψ (fun i W hW hn h => (hf i W hW hn h).2)
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map f) :=
    (J.W_sheafToPresheaf_map_iff_isIso _).mp (J.W_of_isLocallyBijective ψ)
  exact moduleSheaf_isIso_of_underlying _

end ArithCoh.RelativeCanonical
