module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import RequestProject.ClosedImmersion.ProjectiveLinePushforwardCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore


/-! Actual projective embedding and finite presentation of arbitrary line-sheaf
pushforwards on the original vertical component. No cohomology finiteness or
vanishing is assumed or asserted here. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.Projective
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- Literal original C_v as a closed immersion into the exact
projective space of the original arithmetic surface. -/
noncomputable def originalVerticalComponent_projectiveEmbedding
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    originalVerticalComponentScheme C x v hx ⟶
      space (𝓞 K) C.dimension :=
  originalVerticalComponentImmersion C x v hx ≫ C.embedding

/-- Closed immersion of the literal vertical component into the
original projective ambient space, not into a synthetic chosen P^n. -/
theorem originalVerticalComponent_projectiveEmbedding_isClosed
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    IsClosedImmersion
      (originalVerticalComponent_projectiveEmbedding C x v hx) := by
  letI : IsClosedImmersion
      (originalVerticalComponentImmersion C x v hx) :=
    originalVerticalComponent_isClosedImmersion C x v hx
  letI : IsClosedImmersion C.embedding := C.closed
  dsimp [originalVerticalComponent_projectiveEmbedding]
  infer_instance

/-- The ORIGINAL component is compact because its already
constructed morphism to the TRUE finite residue field is proper. -/
theorem originalVerticalComponent_compactSpace
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    CompactSpace (originalVerticalComponentScheme C x v hx) := by
  letI : IsProper
      (originalVerticalComponentToResidueField C x v hx) :=
    originalVerticalComponentToResidueField_isProper C x v hx
  exact QuasiCompact.compactSpace_of_compactSpace
    (originalVerticalComponentToResidueField C x v hx)

/-- Separatedness of the same original component from its
literal projective closed immersion. -/
theorem originalVerticalComponent_isSeparated
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    (originalVerticalComponentScheme C x v hx).IsSeparated := by
  letI : IsProper
      (originalVerticalComponentToResidueField C x v hx) :=
    originalVerticalComponentToResidueField_isProper C x v hx
  constructor
  rw [← terminal.comp_from (originalVerticalComponentToResidueField C x v hx)]
  infer_instance

/-- The original component's projective embedding still lies over
its ACTUAL arithmetic-base morphism, including bad reduction. -/
theorem originalVerticalComponent_projectiveEmbedding_overBase
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    originalVerticalComponent_projectiveEmbedding C x v hx ≫
      structureMap (𝓞 K) C.dimension =
    originalVerticalComponentImmersion C x v hx ≫ C.f := by
  simp only [originalVerticalComponent_projectiveEmbedding, Category.assoc,
    C.overBase]

/-- Actual locally rank-one sheaves have finitely presented pushforwards along
this component's original projective embedding. Compactness constructs the finite
atlas; no finite-presentation or global-generation premise is added. -/
theorem originalVerticalComponent_anyLine_pushforward_isFinitePresentation
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    SheafOfModules.IsFinitePresentation.{0}
      ((Scheme.Modules.pushforward
        (originalVerticalComponent_projectiveEmbedding C x v hx)).obj L) := by
  let D := originalVerticalComponentScheme C x v hx
  let b := originalVerticalComponent_projectiveEmbedding C x v hx
  letI : D.IsSeparated :=
    originalVerticalComponent_isSeparated C x v hx
  letI : CompactSpace D :=
    originalVerticalComponent_compactSpace C x v hx
  letI : IsClosedImmersion b :=
    originalVerticalComponent_projectiveEmbedding_isClosed C x v hx
  have hLocal : ∀ z : D, ∃ U : D.Opens, z ∈ U ∧
      Nonempty (ModuleTrivialOn L U) := by
    intro z
    obtain ⟨U,hz,⟨e⟩⟩ := hL z
    exact ⟨U,hz,⟨lineCoordinatesOfRestrictionIso e⟩⟩
  obtain ⟨𝔘, ⟨A⟩⟩ :=
    exists_finiteAffineAtlas L hLocal
  exact projective_pushforward_isFinitePresentation b L A

end ArithCoh.Faltings.Calculus
