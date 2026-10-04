module

public import RequestProject.SerreLambda.S3BSerreLocalMap
public import RequestProject.SerreLambda.S3BDualCycleSections

/-! The actual affine map to the geometric Serre target is surjective and
has exactly the original Ext kernel. The normalization is the original
signed equation coordinate, followed by the actual source quotient map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom
namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- Actual affine Ext maps to the independent target section module by its
prescribed signed coordinate, without introducing an arbitrary generator. -/
def s3bSerreLocalExtEquiv {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) :
    Ext (ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
      Γ((Scheme.Modules.pushforward C.embedding).obj L, V))
      (ModuleCat.of Γ(space (𝓞 K) C.dimension, V) Γ(omegaPN (𝓞 K) C.dimension, V))
      C.codimension ≃+ Γ(arithmeticSerreTarget C L hL, C.embedding ⁻¹ᵁ V) :=
  (framedExtEquiv (RingHom.ker (C.embedding.app V).hom)
    (sourceLineCoefficientFrame C.embedding L (lineInverseOriginalFrame L hL d.index.2.2)
      V d.affine d.line)
    (omegaCoefficientFrame (𝓞 K) C.dimension V d.index.2.1 d.omega)
    C.codimension).toAddEquiv.trans
  ((equationExtSignedBaseEquiv
    (atlasEquationFamilyOn C.regularImmersion d.index.1 d.equations)
    (atlasEquationFamilyOn_regular C.regularImmersion d.index.1 d.affine d.equations)
    (RingHom.ker (C.embedding.app V).hom)
    (atlasEquationFamilyOn_ideal C.regularImmersion d.index.1 d.affine d.equations)).toAddEquiv.trans
  ((affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V d.affine)).toAddEquiv.trans
    ((serreTargetCoordinates C L hL d.index).e
      (C.embedding ⁻¹ᵁ V) d.preimage_le).symm.toAddEquiv))

/-- The actual local cycle map is exactly the original Ext-class map followed
by the independently prescribed target coordinate equivalence. -/
theorem s3bSerreLocalMap_eq_extEquiv {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    s3bSerreLocalMap C L hL d z =
      s3bSerreLocalExtEquiv C L hL d
        (s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
          V d.affine d.index.2.1 d.omega C.codimension z) := rfl

/-- Every actual geometric target section is represented by an actual cycle. -/
theorem s3bSerreLocalMap_surjective {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) :
    Function.Surjective (s3bSerreLocalMap C L hL d) :=
  (s3bSerreLocalExtEquiv C L hL d).surjective.comp
    (s3bDualCycleExtMap_surjective (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V d.affine d.index.2.1 d.omega
      C.codimension)

/-- The target map has the actual Ext-class kernel, so its kernel is governed
by the original incoming boundary, including the degree-zero case. -/
theorem s3bSerreLocalMap_eq_zero_iff {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    s3bSerreLocalMap C L hL d z = 0 ↔
      s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        V d.affine d.index.2.1 d.omega C.codimension z = 0 := by
  rw [s3bSerreLocalMap_eq_extEquiv]
  exact (s3bSerreLocalExtEquiv C L hL d).map_eq_zero_iff

end ArithCoh.SerreLambda
