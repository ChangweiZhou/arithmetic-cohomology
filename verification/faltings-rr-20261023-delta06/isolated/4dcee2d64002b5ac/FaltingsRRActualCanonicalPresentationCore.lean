/- EXPLICIT GEOMETRIC CARRIERS.
Only the local projection notation is inlined; mathematical bodies and
object specifications are unchanged. Named axiom audits are retained. -/
import FaltingsRRActualFiniteSignedPointGreenNorm
import RequestProject.Archimedean.PrincipalAdjunctionKappa
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.Faltings.Calculus.OriginalGreenCanonicalResidueLogCore

/-!
PRIVATE signature of the CHOSEN canonical Arakelov divisor.
This is a predicate describing its genuine residue-defined point metric,
not a new norm constructor or a supplied determinant/adjunction identity.

The algebraic map eOmega alone cannot encode the canonical metric. Here its
actual local section image is sent through the EXISTING normalized original
adjunction and the EXISTING derivative evaluator. The point norm on O(omega)
is the SAME signed Green metric, with its actual infinite coefficient.

No trace, connecting map, determinant, degree, chi or recurrence occurs in
the predicate. Its existence is the separate choice of a genuine canonical
Arakelov divisor, not an RR conclusion. A final theorem must retain this
object specification rather than silently use a merely algebraic eOmega.
No compilation was run; no full RR theorem is declared here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
local macro "canonicalLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : (canonicalLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve)
  (eOmega : (canonicalLines% actualRRDivisorSheaf) C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve w.embedding i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve w.embedding i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve w.embedding i)
local instance : Algebra ℂ (principalRing C w.embedding i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) _
variable (r : principalRing C w.embedding i a)
local instance : Algebra ℂ (localizedRing C w.embedding i a r) :=
  ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
variable
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve w.embedding = b ≫ (conormalCover C k).ι)
  (q : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W
variable
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0).target)
  (hp : Set.range p.val ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))

/-- Local, literal statement that the chosen presentation represents the
residue-metrized canonical line. Squared norms avoid introducing unrelated
ambient Norm instances. In the original canonical coordinate z at p,
||dz|| = exp(-originalGreenCanonicalResidueLog p). -/
def actualRRCanonicalDivisorPresentationAt : Prop :=
  let L := (canonicalLines% actualRRDivisorSheaf) C.toProjectiveFlatRelativeCurve hregular hdim omega_rel
  let e := (Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve w.embedding)).mapIso eOmega
  ∀ s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding L, W),
    let v := geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve w.embedding L) p.val W hp s
    Real.exp (-2 * omega_rel.2 w) *
        ((actualRRFiniteSheafListPointCore C.toProjectiveFlatRelativeCurve hregular hdim w.embedding hSmooth
          P A hConnected omega_rel.1 omega_rel.1.support.toList p).inner v v).re =
      (‖complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve w.embedding hSmooth
          p W j t hPrincipal x0 0 hzero
          (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q
            W hW hRange (e.hom.app W s))‖ *
        Real.exp (-ArithCoh.Faltings.Calculus.originalGreenCanonicalResidueLog
          C.toProjectiveFlatRelativeCurve w.embedding hSmooth P A hConnected p)) ^ 2


#print axioms actualRRCanonicalDivisorPresentationAt

end ArithCoh.Faltings.RiemannRochConstruction
