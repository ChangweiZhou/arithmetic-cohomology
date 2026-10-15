module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import RequestProject.ClosedImmersion.ProjectivePushforward
public import RequestProject.ProjectiveFiniteness.ProjectiveCohomology
public import RequestProject.RelativeCanonical.LineCoordinates

/-!
# C7 for EVERY line bundle on the literal original vertical component

The preceding Faltings reverse iterations supplied finite H^0/H^1 only for
the particular line i^*N(C_v) through its surface insertion sequence.

For genuine finite-field RR we need both O_{C_v} and arbitrary line
bundles on the SAME original component. No Mathlib finite-field curve
RR theorem exists at the pinned revision. However, the repository
already has more than enough projective finiteness infrastructure.

The literal C_v is a CLOSED SUBSCHEME of the original projective
arithmetic curve X, so the original immersion followed by C.embedding
is a closed immersion into the SAME projective space over O_K.
Properness of C_v over the actual residue field gives compactness
and separatedness; any local line frames yield a finite affine atlas;
the existing ProjectivePushforward theorem yields a finitely
presented pushforward sheaf on the actual projective space.
The existing ProjectiveCohomology theorem then makes all H^q finite
O_K-modules. The existing all-degree, base-linear closed-immersion
comparison transports that back to the literal C_v.

This removes the special "restricted positive twist" limitation
for FINITENESS. It does NOT assert finite-field RR, degree,
arithmetic genus or any ad hoc line-bundle generation.

Every geometric map is a composition of maps already constructed
from the original projective flat curve. No new properness,
finite-presentation, Riemann--Roch or H¹=0 assumptions.

SOURCE-LEVEL CANDIDATE: no compiler/kernel/CI receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.ProjectiveFiniteness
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

/-- Genuine ALL-DEGREE finite O_K-cohomology for ANY locally
rank-one sheaf L on the literal original proper vertical component.
No insertion hypothesis, restricted-positive-line source,
or supplied finite-field dimension is needed. -/
theorem originalVerticalComponent_anyLine_Hq_finiteOK
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    Module.Finite (𝓞 K)
      (HR (baseHom
        (originalVerticalComponentImmersion C x v hx ≫ C.f)) L q) := by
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
  let F := (Scheme.Modules.pushforward b).obj L
  haveI : F.IsFinitePresentation :=
    projective_pushforward_isFinitePresentation b L A
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom (structureMap (𝓞 K) C.dimension)) F q) :=
    projective_fp_sheaf_cohomology_finite (𝓞 K) C.dimension F q
  let e := closedImmersion_sheafH_overBase_linearEquiv
    b L q (structureMap (𝓞 K) C.dimension)
  have hbase := originalVerticalComponent_projectiveEmbedding_overBase C x v hx
  rw [← hbase]
  exact Module.Finite.equiv e

/-- The particular structure line O_Cv is now covered by the
general geometric projective-finiteness theorem; it no longer
needs to be a restriction of an arithmetic-surface line. -/
theorem originalVerticalComponent_structure_Hq_finiteOK
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (q : ℕ) :
    Module.Finite (𝓞 K)
      (HR (baseHom
        (originalVerticalComponentImmersion C x v hx ≫ C.f))
        (SheafOfModules.unit
          (originalVerticalComponentScheme C x v hx).ringCatSheaf) q) :=
  originalVerticalComponent_anyLine_Hq_finiteOK C x v hx
    (SheafOfModules.unit
      (originalVerticalComponentScheme C x v hx).ringCatSheaf)
    (locallyRankOne_unit _) q

end ArithCoh.Faltings.Calculus
