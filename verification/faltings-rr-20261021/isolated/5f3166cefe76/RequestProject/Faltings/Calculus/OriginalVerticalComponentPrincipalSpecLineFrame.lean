module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentBasisSpreading
public import RequestProject.Archimedean.PrincipalTildeBasisFrame
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore

/-!
# Native original Faltings component: sheaf line frame on the principal Spec

The previous producer spreads a native rank-one stalk basis to the
principal localization of the SAME original immersion-ideal section
module.  The existing affine quasicoherent-tilde comparison and
principal tilde-basis donor produce an actual module-SHEAF isomorphism
on the canonical principal affine Spec of that localization.

The target is the TRUE original component ideal sheaf restricted to
an original affine chart, not a replacement abstract line.  This
is an on-support sheaf-frame result on the canonical localization
Spec. The final identification with the embedded basic open of the
original surface, and the global inversion/twist normalization,
remain separate geometric gluing tasks.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => ()
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

/-- Actual original ideal sheaf restricted to an affine chart is the
tilde of ITS OWN affine ideal-module sections, by the donor's true
kernel comparison and original closed-immersion quasicoherence. -/
noncomputable def originalVerticalComponent_affineIdealSectionsTildeIso
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (U : C.X.Opens) (hU : IsAffineOpen U) :
    let i := originalVerticalComponentImmersion C x v hx
    (immersionIdealSheaf i).restrict hU.fromSpec ≅
      tilde (ModuleCat.of Γ(C.X,U) Γ(immersionIdealSheaf i,U)) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  letI : (immersionIdealSheaf i).IsQuasicoherent :=
    originalVerticalComponent_idealSheaf_isQuasicoherent C x v hx
  exact ArithCoh.RelativeCanonical.idealAffineTildeIso i U hU ≪≫
    (tilde.functor Γ(C.X,U)).mapIso (immersionIdealSectionsIso i U).symm

/-- A rank-one basis on the produced principal localization is already
an ACTUAL sheaf trivialization on its principal affine Spec. It is
transported from the same immersion ideal through two existing donors:
the canonical original-ideal affine tilde and principal-tilde-frame
equivalences. The last iso identifies the unique free summand with O. -/
noncomputable def originalVerticalComponent_principalSpecIdealLineFrame
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (U : C.X.Opens) (hU : IsAffineOpen U)
    (r : Γ(C.X,U))
    (b : Basis Unit (Localization (.powers r))
      (LocalizedModule (.powers r)
        Γ(immersionIdealSheaf (originalVerticalComponentImmersion C x v hx),U))) :
    let i := originalVerticalComponentImmersion C x v hx
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(C.X,U) (Localization (.powers r)))))).obj
        ((immersionIdealSheaf i).restrict hU.fromSpec) ≅
      SheafOfModules.unit (Spec (CommRingCat.of
        (Localization (.powers r)))).ringCatSheaf := by
  let i := originalVerticalComponentImmersion C x v hx
  let R := Γ(C.X,U)
  let A := Localization (.powers r)
  let M : ModuleCat R := ModuleCat.of R Γ(immersionIdealSheaf i,U)
  let bOne : Basis (Fin 1) A (LocalizedModule (.powers r) M) :=
    b.reindex unitEquivFinOne
  exact (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R A)))).mapIso
        (originalVerticalComponent_affineIdealSectionsTildeIso C x v hx U hU) ≪≫
    ArithCoh.Archimedean.principalTildeBasisFrame (CommRingCat.of R) M r bOne ≪≫
    ArithCoh.RelativeCanonical.freeOneIso
      ((Spec (CommRingCat.of A)).ringCatSheaf)

/-- For every genuine point of the original vertical component,
some principal localization of a genuine affine surface chart
contains the point AND trivializes the pulled-back ORIGINAL ideal
sheaf there. This is obtained from a proved stalk basis and exact
finite-presentation/affine-tilde frame donors. -/
theorem originalRegularModel_componentIdeal_existsPrincipalSpecLineFrame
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
      Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(C.X,U) (Localization (.powers r)))))).obj
          ((immersionIdealSheaf i).restrict hU.fromSpec) ≅
        SheafOfModules.unit (Spec (CommRingCat.of
          (Localization (.powers r)))).ringCatSheaf) := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨r,hr,⟨b⟩⟩ :=
    originalRegularModel_componentIdeal_existsBasicOpenBasis
      C hregular hdim x v hx U hU z hz
  exact ⟨r,hr,⟨originalVerticalComponent_principalSpecIdealLineFrame
    C x v hx U hU r b⟩⟩

end ArithCoh.Faltings.Calculus
