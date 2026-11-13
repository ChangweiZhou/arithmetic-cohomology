/- EXPLICIT GEOMETRIC CARRIERS.
Only the local projection notation is inlined; mathematical bodies and
object specifications are unchanged. Named axiom audits are retained. -/
import FaltingsRRActualCanonicalPresentationCore

/-! PRIVATE SOURCE ASSEMBLY. Global scope of the CHOSEN genuine
canonical Arakelov divisor already fixed in the RR statement. This merely
quantifies the existing literal local canonical-object definition over its
genuine normalized adjunction charts. No insertion, determinant, residue trace,
degree, chi, recurrence, or adjunction-degree identity is a field. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
local macro "globalCanonicalLines%" n:ident : term =>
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
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : (globalCanonicalLines% actualRRDivisor) C.toProjectiveFlatRelativeCurve)
  (eOmega : (globalCanonicalLines% actualRRDivisorSheaf) C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

/-- To choose a canonical Arakelov divisor is to identify its original Green
metric with the genuine residue-defined canonical metric under eOmega, on
every actual normalized adjunction chart. This does NOT assert that such a
presentation has been constructed from an arbitrary area datum. -/
def actualRRCanonicalDivisorPresentation : Prop :=
  ∀ (w : InfinitePlace K) (i : Fin (C.dimension + 1)),
    letI : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve w.embedding i) :=
      affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding)
        (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve w.embedding i)
    ∀ (a : chartRing C.toProjectiveFlatRelativeCurve w.embedding i),
      letI : Algebra ℂ (principalRing C w.embedding i a) :=
        affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) _
      ∀ (r : principalRing C w.embedding i a),
        letI : Algebra ℂ (localizedRing C w.embedding i a r) :=
          ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
            (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
        ∀ (k : C.regularImmersion.ι)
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
          (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
          (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
          (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
          (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
          (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
          (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth
            p W j t hPrincipal x0).target)
          (hp : Set.range p.val ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding))),
          actualRRCanonicalDivisorPresentationAt C hregular hdim hSmooth
            w (P w) (A w) (hConnected w) omega_rel eOmega i a r k b h q
            W hW hRange p j t hPrincipal x0 hzero hp

#print axioms actualRRCanonicalDivisorPresentation

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRCanonicalDivisorPresentation
