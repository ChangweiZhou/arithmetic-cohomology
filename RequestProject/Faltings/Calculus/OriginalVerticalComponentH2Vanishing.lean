module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentSupportedCohomology
public import RequestProject.SerreLambda.TwoAffineAmplitude
public import RequestProject.SerreLambda.TwoAffineCurveCover
public import RequestProject.SerreLambda.FibreCohomologyVanishing
public import RequestProject.Archimedean.ClosedImmersionPushforwardQuasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Fiber

/-!
# H^q(C_v,L)=0 for q>=2 on the ORIGINAL vertical component

The original vertical component C_v is a genuine closed subscheme of
the actual projective curve fibre over k(v), not the entire fibre.
We reuse the REAL two-affine-open cover of that fibre: push a line
sheaf L on C_v forward through its actual closed immersion t into the
fibre; this is quasicoherent by the existing closed-immersion
pushforward donor. Its H^q on the fibre vanishes in degrees >=2
by the existing two-affine Čech amplitude theorem. Then the existing
all-degree exact closed-immersion sheaf-cohomology comparison transports
that result back to C_v, with no EGA/cohomology vanishing hypothesis.

CRITICAL: NO assertion that H^1(C_v,L) vanishes; for a proper
positive-genus component, that would generally be false.

Inputs: original projective-flat curve C, original vertical height-one
point x over v, actual component map into the fibre, and a locally
rank-one L on that original component. No new affine-cover choices,
finite-flat-horizontal divisor, or fabricated finite-dimensionality
assertions. Source only, no compiler/kernel/CI run.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.ClosedImmersion ArithCoh.SerreLambda ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- All degrees >=2 vanish for the ORIGINAL component's actual
locally rank-one module sheaf. The proof pushes it to the fibre,
whose proven two-affine cover controls cohomological dimension,
then transports back along the original closed immersion. -/
theorem originalVerticalComponent_Hq_subsingleton_of_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((modAb L).H' q ⊤) := by
  let D := originalVerticalComponentScheme C x v hx
  let s := originalFiniteBasePrime v
  let Y := C.f.fiber s
  let t : D ⟶ Y := originalVerticalComponentToFibre C x v hx
  letI : IsClosedImmersion t := by
    change IsClosedImmersion (originalVerticalComponentIdeal C x v hx).subschemeι
    infer_instance
  haveI : IsProper C.f := C.proper
  haveI : IsProper (originalVerticalComponentToResidueField C x v hx) :=
    originalVerticalComponentToResidueField_isProper C x v hx
  haveI : CompactSpace D :=
    QuasiCompact.compactSpace_of_compactSpace
      (originalVerticalComponentToResidueField C x v hx)
  haveI : L.IsQuasicoherent :=
    ArithCoh.SerreLambda.locallyRankOne_isQuasicoherent L hL
  let Q := (Scheme.Modules.pushforward t).obj L
  haveI : Q.IsQuasicoherent :=
    ArithCoh.Archimedean.originalClosedImmersion_pushforward_isQuasicoherent t L
  haveI : IsSeparated (C.f.fiberToSpecResidueField s) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : Y.IsSeparated := by
    constructor
    rw [← terminal.comp_from (C.f.fiberToSpecResidueField s)]
    infer_instance
  obtain ⟨U,V,hU,hV,hcov⟩ := projectiveCurve_fiber_twoAffineCover C s
  have hQ : Subsingleton ((modAb Q).H' q ⊤) :=
    twoAffineCover_Hq_subsingleton Q hU hV hcov q hq
  have e : (modAb Q).H' q ⊤ ≃+ (modAb L).H' q ⊤ :=
    closedImmersion_sheafH_equiv t L q
  exact e.toEquiv.subsingleton_congr.mp hQ

/-- The same vanishing for the ACTUAL original component with its
genuine finite-residue-field structure morphism. q>=2 only. -/
theorem originalVerticalComponent_residueFieldHR_Hq_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) :=
  originalVerticalComponent_Hq_subsingleton_of_locallyRankOne
    C x v hx L hL q hq

/-- A useful regression for the FIRST degree beyond the genuinely
possible H¹ of the proper original component. -/
theorem originalVerticalComponent_H2_subsingleton_of_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    Subsingleton
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L 2) :=
  originalVerticalComponent_residueFieldHR_Hq_subsingleton
    C x v hx L hL 2 (by omega)

end ArithCoh.Faltings.Calculus
