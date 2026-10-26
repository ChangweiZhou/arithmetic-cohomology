module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
public import RequestProject.SerreLambda.SheafTensorSectionCore
public import RequestProject.Vasiu.IdealSheafModules

/-!
# Canonical original vertical-component insertion

This file constructs the ACTUAL arrow N ⟶ N(C_v) on the original arithmetic
surface, not merely an equality of Picard classes or a new formal divisor.

Let i : C_v ⟶ X be Faltings' original height-one component immersion, and
I = i.ker its genuine scheme-theoretic ideal sheaf. The previously constructed
regular-local Cartier proof makes I.toModules a line under explicit regular
integral surface hypotheses. The DRR inverse-cocycle construction then gives
an isomorphism I.toModules ⊗ N(C_v) ≅ N.

The canonical map is the inverse of that actual tensor cancellation, followed
by tensoring I.toModulesι : I.toModules ⟶ O_X with identity on N(C_v), followed
by the original unit comparison O_X ⊗ N(C_v) ≅ N(C_v).

This retains precisely the original ideal inclusion. A later proof must
identify the resulting cokernel with i_*(N(C_v)|_{C_v}) using the actual
closed-immersion restriction unit; no such quotient assertion is silently
made here. Source candidate only; not compiler/kernel checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Tensor multiplication by the ORIGINAL vertical component's actual
ideal-to-structure-sheaf inclusion, without a supplied equation or a
replacement line bundle. -/
noncomputable def originalRegularModel_verticalIdealTensorInclusion
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    sheafTensor (ArithCoh.RelativeCanonical.immersionIdealSheaf
      (originalVerticalComponentImmersion C x v hx)) M ⟶ M := by
  let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
  exact sheafTensorMap (ArithCoh.RelativeCanonical.immersionIdealInclusion
      (originalVerticalComponentImmersion C x v hx)) (𝟙 M) ≫
    (sheafTensorLeftUnitIso M).hom

/-- The genuine positive vertical insertion N → N(C_v).
It is *defined from the actual ideal inclusion* and the original
DRR cocycle cancellation, not from a hypothetical insertion map. -/
noncomputable def originalRegularModel_verticalCanonicalInsertion
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    N ⟶ originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN :=
  (originalRegularModel_verticalPositiveTwist_cancel
      C hregular hdim x v hx N hN).inv ≫
    originalRegularModel_verticalIdealTensorInclusion
      C hregular hdim x v hx N hN

/-- The original canonical insertion has exactly the stipulated
normalization: its composite with the cancellation is multiplication
by the SAME original ideal, with no hidden unit scalar. -/
theorem originalRegularModel_verticalCanonicalInsertion_normalization
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRegularModel_verticalPositiveTwist_cancel
      C hregular hdim x v hx N hN).hom ≫
      originalRegularModel_verticalCanonicalInsertion
        C hregular hdim x v hx N hN =
      originalRegularModel_verticalIdealTensorInclusion
        C hregular hdim x v hx N hN := by
  unfold originalRegularModel_verticalCanonicalInsertion
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- On the original sheafification image of a pure tensor, this
multiplication is induced by the literal original ideal inclusion.
The final left-unit map is the pre-existing sheaf tensor left unitor;
there is no independent scaling choice. -/
theorem originalRegularModel_verticalIdealTensorInclusion_section
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (W : C.X.Opens)
    (a : Γ(ArithCoh.RelativeCanonical.immersionIdealSheaf
      (originalVerticalComponentImmersion C x v hx), W))
    (b : Γ(originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN,W)) :
    let J := ArithCoh.RelativeCanonical.immersionIdealSheaf
      (originalVerticalComponentImmersion C x v hx)
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    (originalRegularModel_verticalIdealTensorInclusion
      C hregular hdim x v hx N hN).app W
        (ArithCoh.SerreLambda.sheafTensorSection J M W
          (a ⊗ₜ[Γ(C.X,W)] b)) =
      (sheafTensorLeftUnitIso M).hom.app W
        (ArithCoh.SerreLambda.sheafTensorSection
          (SheafOfModules.unit C.X.ringCatSheaf) M W
            ((ArithCoh.RelativeCanonical.immersionIdealInclusion
              (originalVerticalComponentImmersion C x v hx)).app W a ⊗ₜ[Γ(C.X,W)] b)) := by
  dsimp only
  simp only [originalRegularModel_verticalIdealTensorInclusion,
    Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  rw [ArithCoh.SerreLambda.sheafTensorSection_map]
  rfl

end ArithCoh.Faltings.Calculus
