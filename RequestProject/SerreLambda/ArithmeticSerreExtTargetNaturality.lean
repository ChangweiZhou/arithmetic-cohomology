module

public import RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates
public import RequestProject.SerreLambda.S3BSerreSourceScalar
public import RequestProject.SerreLambda.S3BSerreLocalMap

/-! The original signed Ext coordinate and the independently constructed
geometric target map give the same actual local section. This is a local
identification used by the single common-resolution source-map comparison;
it is not an assumed residue-trace naturality square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom ArithCoh.Curves
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)
local instance arithmeticSerreExtTargetNaturality_closedImmersion : IsClosedImmersion C.embedding := C.closed
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL

/-- An actual local target section reconstructed from the prescribed signed
Ext coordinate, using the original independently fixed target frame. -/
def serreExtTargetSection {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (ξ : CategoryTheory.Abelian.Ext (ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj L, V))
      (ModuleCat.of Γ(space (𝓞 K) C.dimension, V) Γ(omegaPN (𝓞 K) C.dimension, V))
      C.codimension) :
    Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) :=
  ((serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le).symm
    (affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V d.affine)
      (atlasLineTopExtCoordinate C.embedding L C.regularImmersion d.index.1
        (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
        d.index.2.1 d.omega ξ))

/-- Its defining coordinate is exactly the original signed coordinate,
transported through the original closed-immersion quotient ring. -/
theorem serreExtTargetSection_coordinate {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (ξ) :
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      (serreExtTargetSection C L hL d ξ) =
    affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V d.affine)
      (atlasLineTopExtCoordinate C.embedding L C.regularImmersion d.index.1
        (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
        d.index.2.1 d.omega ξ) :=
  LinearEquiv.apply_symm_apply _ _

/-- On an actual S3B cycle this is the existing geometric local map, with
its original representative and signed coordinate unchanged. -/
theorem serreExtTargetSection_cycle {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    serreExtTargetSection C L hL d
      (s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        V d.affine d.index.2.1 d.omega C.codimension z) =
      s3bSerreLocalMap C L hL d z := rfl

variable {L} {L' : C.X.Modules} (hL' : LocallyRankOne L') (f : L ⟶ L')
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'

/-- Source Ext pullback and the actual tensor/inverse-line target morphism
agree as sections on simultaneous original equation and omega frames. -/
theorem serreExtTargetSection_source_naturality
    {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (d' : SerreAffineFrameData C L' hL' V)
    (hj : d.index.1 = d'.index.1) (ha : d.index.2.1 = d'.index.2.1)
    (ξ : CategoryTheory.Abelian.Ext (ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj L', V))
      (ModuleCat.of Γ(space (𝓞 K) C.dimension, V) Γ(omegaPN (𝓞 K) C.dimension, V))
      C.codimension) :
    serreExtTargetSection C L hL d
      ((CategoryTheory.Abelian.Ext.mk₀ (s3bAffineSectionMap V ((Scheme.Modules.pushforward C.embedding).map f))).comp
        ξ (zero_add C.codimension)) =
      ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)).app V
        (serreExtTargetSection C L' hL' d' ξ) := by
  obtain ⟨⟨j, a, x⟩, hv, he, hw, hl⟩ := d
  obtain ⟨⟨j', a', y⟩, hv', he', hw', hl'⟩ := d'
  dsimp at hj ha
  subst j'
  subst a'
  apply ((serreTargetCoordinates C L hL (j, a, x)).e (C.embedding ⁻¹ᵁ V)
    (SerreAffineFrameData.preimage_le ⟨(j, a, x), hv, he, hw, hl⟩)).injective
  rw [serreExtTargetSection_coordinate C L hL ⟨(j, a, x), hv, he, hw, hl⟩
    ((CategoryTheory.Abelian.Ext.mk₀
      (s3bAffineSectionMap V ((Scheme.Modules.pushforward C.embedding).map f))).comp
        ξ (zero_add C.codimension))]
  change _ = (serreTargetCoordinates C L hL (j, a, x)).e (C.embedding ⁻¹ᵁ V) _
    ((arithmeticSerreTargetMap C hL hL' f).app (C.embedding ⁻¹ᵁ V)
      (serreExtTargetSection C L' hL' ⟨(j, a, y), hv', he', hw', hl'⟩ ξ))
  rw [arithmeticSerreTargetMap_coordinates C hL hL' f j a x y (C.embedding ⁻¹ᵁ V)
      (SerreAffineFrameData.preimage_le ⟨(j, a, x), hv, he, hw, hl⟩)
      (SerreAffineFrameData.preimage_le ⟨(j, a, y), hv', he', hw', hl'⟩)
      (serreExtTargetSection C L' hL' ⟨(j, a, y), hv', he', hw', hl'⟩ ξ),
    serreExtTargetSection_coordinate C L' hL' ⟨(j, a, y), hv', he', hw', hl'⟩ ξ,
    atlasLineTopExtCoordinate_source_morphism, map_mul,
    atlasLineSourceMorphismScalar_coordinate]
  rfl

end Presented
end ArithCoh.SerreLambda
