module

public import RequestProject.ClosedImmersion.FinitePresentation
public import RequestProject.ClosedImmersion.OpenRestriction
public import RequestProject.Curves.FiniteAffineCoverCore

/-! Finite-presentation and quasicoherence from actual local frames.
No affine-section or cohomology-finiteness conclusion is assumed. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over V) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance


namespace ArithCoh.Curves.ModuleTrivialOn
variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}

/-- A local frame is an actual isomorphism on the over-open site. -/
def overIsoUnit (A : ModuleTrivialOn L U) :
    L.over U ≅ SheafOfModules.unit.{u} (X.ringCatSheaf.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V ↦ (A.e V.unop.left (leOfHom V.unop.hom)).toModuleIso)
      (fun {V W} f ↦ by
        ext s
        exact A.res V.unop.left W.unop.left (leOfHom V.unop.hom)
          (leOfHom f.unop.left) s))

/-- Actual local frames restrict along every open immersion. -/
def restrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (A : ModuleTrivialOn L U) : ModuleTrivialOn (L.restrict f) (f ⁻¹ᵁ U) where
  e W hW :=
    let hWU : f ''ᵁ W ≤ U := (f.image_mono hW).trans (f.image_preimage_le U)
    { toFun s := (f.appIso W).hom (A.e (f ''ᵁ W) hWU s)
      invFun r := (A.e (f ''ᵁ W) hWU).symm ((f.appIso W).inv r)
      left_inv s := by simp
      right_inv r := by simp
      map_add' s t := by simp
      map_smul' r t := by
        change (f.appIso W).hom
          (A.e (f ''ᵁ W) hWU ((f.appIso W).inv r • (show Γ(L, f ''ᵁ W) from t))) = _
        rw [map_smul]
        change (f.appIso W).hom ((f.appIso W).inv r * _) = r * _
        simp }
  res W W' hW h s := by
    have hWU : f ''ᵁ W ≤ U := (f.image_mono hW).trans (f.image_preimage_le U)
    dsimp
    rw [A.res _ _ hWU (f.image_mono h)]
    have hn : X.presheaf.map (homOfLE (f.image_mono h)).op ≫ (f.appIso W').hom =
        (f.appIso W).hom ≫ Y.presheaf.map (homOfLE h).op := by
      simp [Scheme.Hom.appIso_hom']
    exact congr($(hn) (A.e (f ''ᵁ W) hWU s))

end ArithCoh.Curves.ModuleTrivialOn

namespace ArithCoh.Curves.FiniteAffineCover
variable {X : Scheme.{u}}

/-- Transport the actual finite affine cover along a scheme isomorphism. -/
def comapIso {Y : Scheme.{u}} (𝔘 : FiniteAffineCover X) (f : Y ⟶ X) [IsIso f] :
    FiniteAffineCover Y where
  ι := 𝔘.ι
  U i := f ⁻¹ᵁ 𝔘.U i
  isAffine i := (𝔘.isAffine i).preimage_of_isIso f
  covers := f.iSup_preimage_eq_top 𝔘.covers

/-- Transport the genuine local frames to a canonical affine Spec chart. -/
def atlasComapIso {Y : Scheme.{u}} {L : X.Modules} {𝔘 : FiniteAffineCover X}
    (A : LineBundleAtlas L 𝔘) (f : Y ⟶ X) [IsIso f] :
    LineBundleAtlas (L.restrict f) (𝔘.comapIso f) :=
  fun i ↦ (A i).restrict f

variable [X.IsSeparated]

/-- A finite affine atlas restricts to any affine open of a separated scheme.
The inherited index set is finite; affineness comes from actual affine preimages. -/
def onAffineOpen (𝔘 : FiniteAffineCover X) (U : X.Opens) (hU : IsAffineOpen U) :
    FiniteAffineCover U.toScheme where
  ι := 𝔘.ι
  U i := U.ι ⁻¹ᵁ 𝔘.U i
  isAffine i := by
    haveI : IsAffine U.toScheme := hU
    haveI : IsAffineHom U.ι := IsAffineHom.of_comp U.ι (terminal.from X)
    exact (𝔘.isAffine i).preimage U.ι
  covers := U.ι.iSup_preimage_eq_top 𝔘.covers

/-- Restrict the genuine local frames to the inherited finite affine atlas. -/
def atlasOnAffineOpen {L : X.Modules} {𝔘 : FiniteAffineCover X}
    (A : LineBundleAtlas L 𝔘) (U : X.Opens) (hU : IsAffineOpen U) :
    LineBundleAtlas (L.restrict U.ι) (𝔘.onAffineOpen U hU) :=
  fun i ↦ (A i).restrict U.ι

end ArithCoh.Curves.FiniteAffineCover

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X : Scheme.{u}} {L : X.Modules} {𝔘 : FiniteAffineCover X}

/-- The actual local frames supply finite local presentations. -/
def lineBundleQuasicoherentData (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.QuasicoherentData.{u, u, u, u} L where
  I := 𝔘.ι
  X := 𝔘.U
  coversTop := (TopologicalSpace.Opens.coversTop_iff (V := 𝔘.U)).mpr 𝔘.covers
  presentation i := SheafOfModules.Presentation.of_isIso.{u, u, u} (A i).overIsoUnit.inv
    (SheafOfModules.presentationUnit (R := X.ringCatSheaf.over (𝔘.U i)))

instance (A : LineBundleAtlas L 𝔘) : (lineBundleQuasicoherentData A).IsFinitePresentation where
  isFinite_presentation i := by
    dsimp [lineBundleQuasicoherentData]
    infer_instance

/-- An invertible sheaf given by genuine finite local frames is finitely presented. -/
theorem lineBundle_isFinitePresentation (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.IsFinitePresentation.{u} L := by
  constructor
  exact ⟨lineBundleQuasicoherentData A, inferInstance⟩

/-- The same genuine line-bundle atlas proves Mathlib quasicoherence. -/
theorem lineBundle_isQuasicoherent (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.IsQuasicoherent.{u} L :=
  (lineBundleQuasicoherentData A).isQuasicoherent

end ArithCoh.ClosedImmersion
