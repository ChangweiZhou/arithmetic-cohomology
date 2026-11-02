module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPrincipalOpenSquare
public import RequestProject.RelativeCanonical.PullbackUnit

/-!
# The actual vertical immersion ideal has a line frame on the original open

The SAME original module sheaf is pulled through the proved over-surface
principal-localization square and its frame on Spec R[1/r]. We now descend
the frame along the canonical isomorphism to the actual surface basic open.
The descent is the standard pullbackComp / pullbackId / unit comparison;
no second sheaf, synthetic local ring or chosen line bundle is introduced.

This closes the on-support *module-sheaf local frame* at source level.
The ideal-inclusion regular equation and the corresponding original
IdealSheafData.IsInvertible witness still require comparison with
i.ker.toModules, which is not silently identified here.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

/-- A line frame for the actual source module over the canonical
principal localization descends uniquely to a frame on the original
basic-open subscheme, via the proved *over-X* open-immersion comparison. -/
noncomputable def originalAffinePrincipalLocalization_descentLineFrame
    (X : Scheme.{0}) (F : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) (r : Γ(X,U))
    (h : let j := Spec.map (CommRingCat.ofHom
            (algebraMap Γ(X,U) (Localization (.powers r))))
      (Scheme.Modules.pullback j).obj (F.restrict hU.fromSpec) ≅
        SheafOfModules.unit (Spec (CommRingCat.of
          (Localization (.powers r)))).ringCatSheaf) :
    F.restrict (X.basicOpen r).ι ≅
      SheafOfModules.unit (X.basicOpen r).toScheme.ringCatSheaf := by
  let W := X.basicOpen r
  let E := originalAffinePrincipalLocalizationOverOpenIso X U hU r
  let G := F.restrict W.ι
  let T := originalAffinePrincipalLocalization_originalSheafSquare X F U hU r ≪≫ h
  exact
    ((Scheme.Modules.pullbackId W.toScheme).app G).symm ≪≫
    ((Scheme.Modules.pullbackCongr E.inv_hom_id).app G).symm ≪≫
    ((Scheme.Modules.pullbackComp E.inv E.hom).app G).symm ≪≫
    (Scheme.Modules.pullback E.inv).mapIso T ≪≫
    pullbackUnitIso E.inv

variable {K : Type} [Field K] [NumberField K]

/-- The actual original vertical-component immersion's ideal sheaf,
not an auxiliary Cartier line, is a line on the genuine principal
surface open determined by the original affine-localized basis. -/
noncomputable def originalVerticalComponent_originalBasicOpenIdealLineFrame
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
    (immersionIdealSheaf i).restrict (C.X.basicOpen r).ι ≅
      SheafOfModules.unit (C.X.basicOpen r).toScheme.ringCatSheaf :=
  originalAffinePrincipalLocalization_descentLineFrame C.X
    (immersionIdealSheaf (originalVerticalComponentImmersion C x v hx))
    U hU r (originalVerticalComponent_principalSpecIdealLineFrame C x v hx U hU r b)

/-- At EVERY point of the original vertical component, a genuine
principal basic-open neighborhood of the ORIGINAL arithmetic surface
carries an actual module-sheaf line frame of the same immersion ideal.
The input conditions are genuine original regular-integral-model
hypotheses, not supplied Cartier/finite-flat-divisor data. -/
theorem originalRegularModel_componentIdeal_existsActualOpenLineFrame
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
    ∃ (W : C.X.Opens), i z ∈ W ∧
      Nonempty ((immersionIdealSheaf i).restrict W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨r,hr,⟨b⟩⟩ :=
    originalRegularModel_componentIdeal_existsBasicOpenBasis
      C hregular hdim x v hx U hU z hz
  exact ⟨C.X.basicOpen r,hr,
    ⟨originalVerticalComponent_originalBasicOpenIdealLineFrame C x v hx U hU r b⟩⟩

end ArithCoh.Faltings.Calculus
