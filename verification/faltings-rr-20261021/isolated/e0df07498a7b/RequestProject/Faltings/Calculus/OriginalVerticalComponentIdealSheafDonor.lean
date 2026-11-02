module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentStalkRankOne
public import RequestProject.ClosedImmersion.ClosedImmersionPushforwardQuasicoherentCore

/-!
# Original Faltings component: genuine ideal sheaf and finite-presentation donor

The original component is not finite-flat over the Dedekind base.  In
particular we do NOT insert it into DRR's horizontal RelEffCartierDivisor.

Instead we apply the existing closed-immersion ideal-quasicoherence
construction to the SAME native component inclusion and the already
proved projective-surface Noetherianity.  This gives the two precise
global prerequisites for spreading the rank-one stalk generators to
Cartier frames.  Neither a local equation nor invertibility is assumed.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The sheaf is the actual kernel of the ORIGINAL vertical-component
immersion, not an auxiliary locally-free model.  Its quasicoherence is
proved by the existing closed-immersion donor. -/
theorem originalVerticalComponent_idealSheaf_isQuasicoherent
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    (immersionIdealSheaf (originalVerticalComponentImmersion C x v hx)).IsQuasicoherent := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  exact ArithCoh.RelativeCanonical.immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion i

/-- On every original surface affine chart, the SAME ideal sheaf's
section module has finite presentation.  No affine-total-surface
hypothesis and no supplied finite-presentation record are used. -/
theorem originalVerticalComponent_idealSheaf_affineFinitePresentation
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (U : C.X.Opens) (hU : IsAffineOpen U) :
    Module.FinitePresentation Γ(C.X,U)
      Γ(immersionIdealSheaf (originalVerticalComponentImmersion C x v hx),U) := by
  letI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  exact immersionIdealSections_finitePresentation
    (originalVerticalComponentImmersion C x v hx) U hU

end ArithCoh.Faltings.Calculus
