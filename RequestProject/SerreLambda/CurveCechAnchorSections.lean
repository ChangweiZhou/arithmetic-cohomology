module

public import RequestProject.SerreLambda.S3BSerreCoefficientCech

/-! The actual ambient-pushforward Čech smart truncation is the one on the
literal preimage standard cover of the curve. Its section maps are identities,
with the already-proved reconciliation of the two base-ring actions. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechSys ArithCoh.SheafCech
  ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

section SystemMaps
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
  {X Y : TopCat} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
  {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat}
  (ρ : SheafRAction R F) (σ : SheafRAction R G)
  (O : OpenSys X ι) (U : OpenSys Y ι)
  (f : CechSystemMap (baseCechSystem ρ O) (baseCechSystem σ U))

/-- An actual map of section systems restricts to the original smart
truncations; no isomorphism of cohomology modules is used to choose this map. -/
def sectionSystemTruncationMap : TwoTermHom (baseCechBoundary ρ O 1)
    (baseCechBoundary σ U 1) where
  f0 := f.concentrated 1
  f1 :=
    { toFun c := ⟨f.concentrated 2 c.val, by
        apply Subtype.ext
        change (baseCechSystem σ U).d (f.cochains c.val.val) = 0
        rw [← f.comm_d]
        have hc : (baseCechSystem ρ O).d c.val.val = 0 := congrArg Subtype.val c.property
        rw [hc, map_zero]⟩
      map_add' a b := Subtype.ext ((f.concentrated 2).map_add _ _)
      map_smul' r a := Subtype.ext ((f.concentrated 2).map_smul _ _) }
  comm := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    apply Subtype.ext
    exact (f.comm_d b.val).symm

end SystemMaps

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)

/-- Pull back the original projective standard system, retaining each
finite-index intersection literally. -/
def curveAnchorOpenSys : OpenSys C.X.toTopCat (Fin (C.dimension + 1)) where
  O I := C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O I
  union I J := by
    change C.embedding ⁻¹ᵁ (pnSys (𝓞 K) C.dimension).O (I ∪ J) = _
    rw [(pnSys (𝓞 K) C.dimension).union]
    rfl

/-- This anchor cover is genuinely affine, even when the line bundle is not
trivial on its whole members. -/
def curveAnchorAffineCover : FiniteAffineCover C.X where
  ι := Fin (C.dimension + 1)
  U i := (curveAnchorOpenSys C).O {i}
  isAffine i := by
    haveI := C.closed
    exact (isAffineOpen_stdInter (R := 𝓞 K) (N := C.dimension)
      (Finset.singleton_nonempty i)).preimage C.embedding
  covers := by
    apply C.embedding.iSup_preimage_eq_top
    simpa only [pnSys_O, stdInter, Finset.inf_singleton] using
      (iSup_stdOpen (𝓞 K) C.dimension)

def curveAnchorSectionSystemMap :
    CechSystemMap
      (baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L)) (pnSys (𝓞 K) C.dimension))
      (baseCechSystem (baseAction (baseHom C.f) L) (curveAnchorOpenSys C)) where
  app I := (curveCoefficientSectionsOver C L ((pnSys (𝓞 K) C.dimension).O I)).toLinearMap
  naturality h x := rfl

def curveAnchorSectionSystemInv :
    CechSystemMap
      (baseCechSystem (baseAction (baseHom C.f) L) (curveAnchorOpenSys C))
      (baseCechSystem (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L)) (pnSys (𝓞 K) C.dimension)) where
  app I := (curveCoefficientSectionsOver C L ((pnSys (𝓞 K) C.dimension).O I)).symm.toLinearMap
  naturality h x := rfl

/-- The actual forward map from ambient sections to curve sections. -/
def curveAnchorTruncationMap : TwoTermHom (commonCechTruncation C L)
    (baseCechBoundary (baseAction (baseHom C.f) L) (curveAnchorOpenSys C) 1) :=
  sectionSystemTruncationMap _ _ _ _ (curveAnchorSectionSystemMap C L)

/-- The literal inverse map of the same section systems. -/
def curveAnchorTruncationInv :
    TwoTermHom (baseCechBoundary (baseAction (baseHom C.f) L) (curveAnchorOpenSys C) 1)
      (commonCechTruncation C L) :=
  sectionSystemTruncationMap _ _ _ _ (curveAnchorSectionSystemInv C L)

/-- Both inverse identities hold on the original section-valued cochains. -/
def curveAnchorTruncationEquiv : TwoTermHomotopyEquiv (commonCechTruncation C L)
    (baseCechBoundary (baseAction (baseHom C.f) L) (curveAnchorOpenSys C) 1) where
  hom := curveAnchorTruncationMap C L
  inv := curveAnchorTruncationInv C L
  homInvId := TwoTermHomotopy.refl _
  invHomId := TwoTermHomotopy.refl _

theorem curveAnchorTruncationMap_isQuasiIso : IsQuasiIso (curveAnchorTruncationMap C L) :=
  (curveAnchorTruncationEquiv C L).isQuasiIso

end ArithCoh.SerreLambda
