module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPrincipalSpecLineFrame
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Canonical principal Spec is the ORIGINAL surface's basic open

The preceding principal-Spec frame is no longer left with an
abstract Spec: the original affine chart's actual basic open has
canonical affine presentation by the SAME principal localization,
using Mathlib's IsAffineOpen.isoSpec and IsLocalization.algEquiv.

This is the scheme-geometric bridge; transport of the original
ideal-sheaf pullback over the comparison iso and verification of
the original inclusion remain the next leaf.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

/-- A true scheme isomorphism, not only a homeomorphism or
an equality of topological basic opens. The ring equivalence
comes from the canonical restriction of the original surface
structure sheaf. -/
noncomputable def originalAffinePrincipalBasicOpenIso
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    (X.basicOpen r).toScheme ≅
      Spec (CommRingCat.of (Localization (.powers r))) := by
  let W := X.basicOpen r
  letI : IsLocalization.Away r Γ(X,W) := hU.isLocalization_basicOpen r
  let e : Localization.Away r ≃ₐ[Γ(X,U)] Γ(X,W) :=
    IsLocalization.algEquiv (Submonoid.powers r) _ _
  exact (hU.basicOpen r).isoSpec ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.op

variable {K : Type} [Field K] [NumberField K]

/-- At every actual original component point the SAME principal
neighborhood simultaneously contains that point, carries a
pulled-back genuine ideal-sheaf line frame, and is canonically
the corresponding open subscheme of the original arithmetic
surface. All terms refer to the single denominator r. -/
theorem originalRegularModel_componentIdeal_existsCanonicalPrincipalChart
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (U : C.X.Opens) (hU : IsAffineOpen U)
    (z : originalVerticalComponentScheme C x v hx)
    (hz : originalVerticalComponentImmersion C x v hx z ∈ U) :
    let i := originalVerticalComponentImmersion C x v hx
    ∃ (r : Γ(C.X,U)),
      i z ∈ C.X.basicOpen r ∧
      Nonempty ((C.X.basicOpen r).toScheme ≅
        Spec (CommRingCat.of (Localization (.powers r)))) ∧
      Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(C.X,U) (Localization (.powers r)))))).obj
          ((immersionIdealSheaf i).restrict hU.fromSpec) ≅
        SheafOfModules.unit (Spec (CommRingCat.of
          (Localization (.powers r)))).ringCatSheaf) := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨r,hr,hle⟩ :=
    originalRegularModel_componentIdeal_existsPrincipalSpecLineFrame
      C hregular hdim x v hx U hU z hz
  exact ⟨r,hr,⟨originalAffinePrincipalBasicOpenIso C.X U hU r⟩,hle⟩

end ArithCoh.Faltings.Calculus
