module

public import RequestProject.Mumford.ExternalTensorOpenIso
public import RequestProject.SerreLambda.FullCechFlatness
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent

/-!
# Genuine affine and acyclic external Čech rectangles

The original pullback square constructs a finite affine rectangle cover. The
original two line atlases construct actual external tensor frames on this
cover. Affineness and all positive-degree sheaf cohomology vanishing on
nonempty Čech rectangles are then theorems of that geometry.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite TopologicalSpace Finset
open scoped TensorProduct

namespace ArithCoh.Mumford.ProductCechGeometry

open ExternalTensorOpenIso ExternalTensorSections
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.SheafCoh ArithCoh.SheafCech

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}

/-- Tensor chart coordinates commute with the original sheaf restriction maps. -/
def tensorFrameAtlas {Z : Scheme.{0}} {H J : Z.Modules} {ι : Type}
    (O : ι → Z.Opens) (A : ∀ i, ModuleTrivialOn H (O i))
    (B : ∀ i, ModuleTrivialOn J (O i)) (hO : (⨆ i, O i) = ⊤)
    (i : ι) : ModuleTrivialOn (sheafTensor H J) (O i) where
  e W hW := tensorLineCoordinate O A B hO i W hW
  res W W' hW h z := by
    let e := tensorLineFrameIso O A B hO
    change chartSections _ i (h.trans hW)
        (e.hom.app W' ((sheafTensor H J).presheaf.map (homOfLE h).op z)) =
      resO h (chartSections _ i hW (e.hom.app W z))
    have hn := PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op z
    change e.hom.app W' ((sheafTensor H J).presheaf.map (homOfLE h).op z) =
      chartRes h (e.hom.app W z) at hn
    rw [hn]
    exact chartSections_res _ i hW h _

theorem tensorFrameAtlas_tmul {Z : Scheme.{0}} {H J : Z.Modules} {ι : Type}
    (O : ι → Z.Opens) (A : ∀ i, ModuleTrivialOn H (O i))
    (B : ∀ i, ModuleTrivialOn J (O i)) (hO : (⨆ i, O i) = ⊤)
    (i : ι) (W : Z.Opens) (hW : W ≤ O i) (x : Γ(H, W)) (y : Γ(J, W)) :
    (tensorFrameAtlas O A B hO i).e W hW
      (sheafTensorSection H J W (x ⊗ₜ[Γ(Z, W)] y)) =
        (A i).e W hW x * (B i).e W hW y :=
  tensorLineCoordinate_tmul O A B hO i W hW x y

variable (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
  (a : P ⟶ X) (b : P ⟶ Y) (h : IsPullback a b f g)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  (AX : LineBundleAtlas F UX) (AY : LineBundleAtlas G UY)

def coverRectangle (t : UX.ι × UY.ι) : P.Opens :=
  a ⁻¹ᵁ UX.U t.1 ⊓ b ⁻¹ᵁ UY.U t.2

theorem coverRectangle_covers : (⨆ t, coverRectangle a b UX UY t) = ⊤ := by
  apply top_unique
  intro z hz
  have hx : a z ∈ ⨆ i, UX.U i := by rw [UX.covers]; trivial
  have hy : b z ∈ ⨆ j, UY.U j := by rw [UY.covers]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hy
  exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩

include h in
/-- Every member of the actual rectangle cover is affine by its actual tensor spectrum. -/
theorem coverRectangle_isAffine (t : UX.ι × UY.ι) :
    IsAffineOpen (coverRectangle a b UX UY t) := by
  change IsAffine (productOpen a b (UX.U t.1) (UY.U t.2)).toScheme
  exact IsAffine.of_isIso
    (openProductSpecIso f g a b h (UX.U t.1) (UY.U t.2) (UX.isAffine t.1) (UY.isAffine t.2)).hom

/-- A finite genuine affine cover constructed on the original product scheme. -/
def rectangleCover : FiniteAffineCover P where
  ι := UX.ι × UY.ι
  U := coverRectangle a b UX UY
  isAffine := coverRectangle_isAffine f g a b h UX UY
  covers := coverRectangle_covers a b UX UY

def leftPullbackAtlas (t : UX.ι × UY.ι) :
    ModuleTrivialOn ((Scheme.Modules.pullback a).obj F) (coverRectangle a b UX UY t) :=
  (pullbackCoordinates a (AX t.1)).mono inf_le_left

def rightPullbackAtlas (t : UX.ι × UY.ι) :
    ModuleTrivialOn ((Scheme.Modules.pullback b).obj G) (coverRectangle a b UX UY t) :=
  (pullbackCoordinates b (AY t.2)).mono inf_le_right

/-- Original external tensor frames from the actual two pulled-back atlases. -/
def externalRectangleAtlas : LineBundleAtlas (externalSheaf a b F G)
    (rectangleCover f g a b h UX UY) :=
  tensorFrameAtlas (coverRectangle a b UX UY)
    (leftPullbackAtlas a b F UX UY AX) (rightPullbackAtlas a b G UX UY AY)
    (coverRectangle_covers a b UX UY)

include f g h UX UY AX AY in
/-- The actual finite tensor atlas gives genuine quasicoherence. -/
theorem externalSheaf_isQuasicoherent :
    SheafOfModules.IsQuasicoherent (externalSheaf a b F G) :=
  ArithCoh.ClosedImmersion.lineBundle_isQuasicoherent
    (externalRectangleAtlas f g a b h F G UX UY AX AY)

include f g h UX UY AX AY in
/-- Its finite presentation likewise follows from the genuine local frames. -/
theorem externalSheaf_isFinitePresentation :
    SheafOfModules.IsFinitePresentation (externalSheaf a b F G) :=
  ArithCoh.ClosedImmersion.lineBundle_isFinitePresentation
    (externalRectangleAtlas f g a b h F G UX UY AX AY)

include UX AX in
/-- Actual local rank one of each factor, derived from its original covering atlas. -/
theorem left_locallyRankOne : LocallyRankOne F :=
  locallyRankOne_of_frames UX.U AX UX.covers

include UY AY in
theorem right_locallyRankOne : LocallyRankOne G :=
  locallyRankOne_of_frames UY.U AY UY.covers

section CechRectangles
variable [LinearOrder UX.ι] [LinearOrder UY.ι]

abbrev leftOpen (I : Finset UX.ι) : X.Opens := (stdSys ⊤ UX.U).O I
abbrev rightOpen (J : Finset UY.ι) : Y.Opens := (stdSys ⊤ UY.U).O J

/-- The literal original rectangle open, independent of the live chain-map construction. -/
def rectangleOpen (I : Finset UX.ι) (J : Finset UY.ι) : P.Opens :=
  a ⁻¹ᵁ leftOpen UX I ⊓ b ⁻¹ᵁ rightOpen UY J

variable [X.IsSeparated] [Y.IsSeparated]

include h in
/-- Nonempty factor intersections are affine; their actual fibre product is affine. -/
theorem rectangle_isAffine (I : Finset UX.ι) (J : Finset UY.ι)
    (hI : I.Nonempty) (hJ : J.Nonempty) : IsAffineOpen (rectangleOpen a b UX UY I J) := by
  have hXI : IsAffineOpen (leftOpen UX I) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine UX I hI
  have hYJ : IsAffineOpen (rightOpen UY J) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine UY J hJ
  change IsAffine (productOpen a b (leftOpen UX I) (rightOpen UY J)).toScheme
  exact IsAffine.of_isIso (openProductSpecIso f g a b h _ _ hXI hYJ).hom

/-- Each nonempty rectangle inherits actual tensor coordinates from a genuine cover member. -/
def rectangleFrame (I : Finset UX.ι) (J : Finset UY.ι)
    (hI : I.Nonempty) (hJ : J.Nonempty) :
    ModuleTrivialOn (externalSheaf a b F G) (rectangleOpen a b UX UY I J) :=
  (externalRectangleAtlas f g a b h F G UX UY AX AY
    (Classical.choose hI, Classical.choose hJ)).mono
      (inf_le_inf (a.preimage_mono (stdSys_le ⊤ UX.U (Classical.choose_spec hI)))
        (b.preimage_mono (stdSys_le ⊤ UY.U (Classical.choose_spec hJ))))

include h AX AY in
/-- Positive-degree abelian sheaf cohomology really vanishes on every such rectangle. -/
theorem rectangle_Hq_subsingleton (I : Finset UX.ι) (J : Finset UY.ι)
    (hI : I.Nonempty) (hJ : J.Nonempty) (q : ℕ) (hq : 0 < q) :
    Subsingleton ((modAb (externalSheaf a b F G)).H' q (rectangleOpen a b UX UY I J)) := by
  haveI := externalSheaf_isQuasicoherent f g a b h F G UX UY AX AY
  exact ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent
    (externalSheaf a b F G) (rectangle_isAffine f g a b h UX UY I J hI hJ) q hq

include h AX AY in
/-- The all-degree acyclicity input for the genuine double Čech free resolution. -/
theorem rectangle_acyclic : ∀ (I : Finset UX.ι) (J : Finset UY.ι),
    I.Nonempty → J.Nonempty → ∀ q, 0 < q →
      Subsingleton ((modAb (externalSheaf a b F G)).H' q (rectangleOpen a b UX UY I J)) :=
  fun I J hI hJ q hq => rectangle_Hq_subsingleton f g a b h F G UX UY AX AY I J hI hJ q hq

end CechRectangles

end ArithCoh.Mumford.ProductCechGeometry
