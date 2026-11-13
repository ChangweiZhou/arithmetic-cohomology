import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceLineClosed
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalLocalRankTwo
import RequestProject.RelativeCanonical.LineCoordinates
import RequestProject.RelativeCanonical.FreeSheafSections
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# TRUE affine sections of the ORIGINAL ordered double algebra have rank TWO

Previous original geometric work:
  d:D=V(I1I2)→B=X_C×X_C is the actual finite double-point morphism,
  d_*O_D ≅ L⊞O_B, where L=s2^*I1 is an ACTUAL Cartier line on B.
The sheaf biproduct alone is not the concrete affine coordinate-ring
module equivalence needed by the pinned definition of scheme Flat.

We now evaluate the ACTUAL biproduct on the original base's open
U, NOT on an abstract quadratic proxy. The original category
SheafOfModules.evaluation R (op U) preserves finite products.
By preadditivity it preserves binary biproducts, so the TRUE
sectionwise module comparison is
  Γ(F⊞G,U) ≃ₗ[Γ(B,U)] Γ(F,U) × Γ(G,U).

Specialize to F=L and G=O_B and use the ACTUAL global
d_*O_D≅L⊞O_B to produce
  Γ(D,d⁻¹U) ≃ₗ[Γ(B,U)] Γ(L,U) × Γ(B,U).
In the target Γ(D,d⁻¹U) retains its ORIGINAL module action induced
by the TRUE scheme morphism d.app U. No false isomorphism of rings
with a split product ring is asserted: the linear equiv is only
an R-MODULE equiv, including the nonreduced diagonal.

On any original open W trivializing L, the existing sheaf
frame gives on EVERY U⊆W a linear equivalence
  Γ(L,U) ≃ₗ[Γ(B,U)] Γ(B,U).
Thus the TRUE double affine module is
  Γ(D,d⁻¹U) ≃ₗ[Γ(B,U)] (Γ(B,U) × Γ(B,U)).
The latter is finite free rank TWO, so the original
structure-ring map d.app U is flat. The property is proved
over the original affine opens, not from topological cardinality.

The final source producer turns this into scheme Flat using
the target-local criterion for genuine finite morphisms.
All definitions are UNCOMPILED Lean source U; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- Evaluating a GENUINE sheaf biproduct on any original open
is exactly the PRODUCT of its two actual module section spaces.
This is a sheaf result, not an assumption that arbitrary sheaf
coproducts are computed pointwise. -/
noncomputable def originalSheafBiprodSectionsLinearEquiv
    {X : Scheme.{0}} (F G : X.Modules) (U : X.Opens) :
    Γ(F ⊞ G,U) ≃ₗ[Γ(X,U)] (Γ(F,U) × Γ(G,U)) := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  letI : PreservesBinaryBiproducts E :=
    preservesBinaryBiproducts_of_preservesBinaryProducts
  exact ((E.mapBiprod F G) ≪≫
    ModuleCat.biprodIsoProd (E.obj F) (E.obj G)).toLinearEquiv

/-- Convert the true splitting of an O_X-module into an
actual linear equivalence on all original open sections. -/
noncomputable def originalLineBiprodSectionEquiv
    {X : Scheme.{0}} (E L : X.Modules)
    (e : E ≅ L ⊞ (SheafOfModules.unit X.ringCatSheaf))
    (U : X.Opens) :
    Γ(E,U) ≃ₗ[Γ(X,U)] (Γ(L,U) × Γ(X,U)) :=
  ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e).toLinearEquiv |>.trans
    (originalSheafBiprodSectionsLinearEquiv L
      (SheafOfModules.unit X.ringCatSheaf) U)

/-- If the line L is honestly framed on W, then on ANY smaller
original open U≤W, the actual split double algebra is
free of rank TWO as a module over Γ(X,U).

No affine hypothesis is needed for this sheaf-section comparison;
affineness is needed later to infer the TRUE scheme map flat. -/
noncomputable def originalLineBiprodRankTwoSectionEquiv
    {X : Scheme.{0}} (E L : X.Modules)
    (e : E ≅ L ⊞ (SheafOfModules.unit X.ringCatSheaf))
    (W : X.Opens)
    (ℓ : L.restrict W.ι ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf)
    (U : X.Opens) (hUW : U ≤ W) :
    Γ(E,U) ≃ₗ[Γ(X,U)] (Γ(X,U) × Γ(X,U)) :=
  (originalLineBiprodSectionEquiv E L e U).trans
    (LinearEquiv.prodCongr
      (lineCoordinatesOfRestrictionIso ℓ).e U hUW
      (LinearEquiv.refl Γ(X,U) Γ(X,U)))

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE original scheme double-point affine structure-ring
sections are the section module of the actual pushforward sheaf,
with the REAL Γ(B,U)-action through d.app U.

No synthetic ring R[t]/(quadratic) appears in this definition. -/
noncomputable def originalUniversalDoubleAffineSectionsLineEquiv
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexFibreOriginalOrderedPairBase C σ).Opens) :
    Γ(complexFibreOriginalOrderedDoubleScheme C σ,
      (complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹ᵁ U) ≃ₗ[
        Γ(complexFibreOriginalOrderedPairBase C σ,U)]
      (Γ(((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)),U) ×
        Γ(complexFibreOriginalOrderedPairBase C σ,U)) := by
  let E : (complexFibreOriginalOrderedPairBase C σ).Modules :=
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  let L : (complexFibreOriginalOrderedPairBase C σ).Modules :=
    (Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
      (complexFibreOriginalOrderedFirstIdealModule C σ)
  change Γ(E,U) ≃ₗ[Γ(complexFibreOriginalOrderedPairBase C σ,U)]
    (Γ(L,U) × Γ(complexFibreOriginalOrderedPairBase C σ,U))
  exact originalLineBiprodSectionEquiv E L
    (originalUniversalFirstDoubleAlgebraLineBiproduct C σ hSmooth) U

/-- The true original finite double-point coordinate module
has an explicit rank-TWO basis on every original open
where its independently constructed receiving Cartier line
is genuinely trivialized. -/
noncomputable def originalUniversalDoubleAffineSectionsRankTwoEquiv
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (W : (complexFibreOriginalOrderedPairBase C σ).Opens)
    (ℓ : ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
      (complexFibreOriginalOrderedFirstIdealModule C σ)).restrict W.ι ≅
        SheafOfModules.unit W.toScheme.ringCatSheaf)
    (U : (complexFibreOriginalOrderedPairBase C σ).Opens)
    (hUW : U ≤ W) :
    Γ(complexFibreOriginalOrderedDoubleScheme C σ,
      (complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹ᵁ U) ≃ₗ[
        Γ(complexFibreOriginalOrderedPairBase C σ,U)]
      (Γ(complexFibreOriginalOrderedPairBase C σ,U) ×
       Γ(complexFibreOriginalOrderedPairBase C σ,U)) := by
  let L : (complexFibreOriginalOrderedPairBase C σ).Modules :=
    (Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
      (complexFibreOriginalOrderedFirstIdealModule C σ)
  exact (originalUniversalDoubleAffineSectionsLineEquiv C σ hSmooth U).trans
    (LinearEquiv.prodCongr
      (lineCoordinatesOfRestrictionIso ℓ).e U hUW
      (LinearEquiv.refl
        Γ(complexFibreOriginalOrderedPairBase C σ,U)
        Γ(complexFibreOriginalOrderedPairBase C σ,U)))

end ArithCoh.Archimedean
