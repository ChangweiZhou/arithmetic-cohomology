import FaltingsRRActualFiniteSignedPointGreenNorm
import RequestProject.Archimedean.PrincipalAdjunctionKappa
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.Faltings.Calculus.Theorem1OriginalGreenResidueCovariance
import RequestProject.Faltings.Calculus.Theorem1OriginalGreenJetResidue
import FaltingsRRActualCanonicalPresentationCore

/-!
PRIVATE SOURCE-ONLY signature of the CHOSEN canonical Arakelov divisor.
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
set_option quotPrecheck false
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
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (canonicalLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (canonicalLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C₀ w.embedding i) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding)
    (complexFibreCurveChartOpen C₀ w.embedding i)
variable (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
local instance : Algebra ℂ (principalRing C w.embedding i a) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) _
variable (r : principalRing C w.embedding i a)
local instance : Algebra ℂ (localizedRing C w.embedding i a r) :=
  ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
variable
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (q : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C₀ w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
variable
  (p : ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding)
  (j : W ≤ (complexFibreChosenChart (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint (C.toProjectiveFlatRelativeCurve) w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p W j t hPrincipal x0).target)
  (hp : Set.range p.val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))

/-- The local canonical differential is not a chosen normalized vector:
it is the inverse image of the ACTUAL universal differential of f under
the existing normalized original adjunction and the given presentation. -/
def actualRRCanonicalDifferentialSection
    (f : ComplexFibreOpenSectionRing C₀ w.embedding W) :
    Γ(complexLine C₀ w.embedding
      ((canonicalLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel), W) :=
  let e := (Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmega
  e.inv.app W
    ((actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q
      W hW hRange).symm (KaehlerDifferential.D ℂ _ f))

/-- Literal local residue-metric cancellation. The SAME regular Green
coefficient on O(p) cancels the norm of the actual df. Thus the dt/t unit
has squared norm one before the other-point factors are included.
No connecting-map scalar or determinant isometry is a hypothesis here. -/
theorem actualRRCanonicalDifferential_green_pole_cancel_sq
    (hcanonical : actualRRCanonicalDivisorPresentationAt C hregular hdim hSmooth
      w P A hConnected omega_rel eOmega i a r k b h q W hW hRange
      p j t hPrincipal x0 hzero hp)
    (f : ComplexFibreOpenSectionRing C₀ w.embedding W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C₀ w.embedding hSmooth
        p W j t hPrincipal x0 0).toRingHom = Ideal.span {f}) :
    let L := (canonicalLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
    let s := actualRRCanonicalDifferentialSection C hregular hdim hSmooth
      w omega_rel eOmega i a r k b h q W hW hRange f
    let v := geometricComplexPointSection (complexLine C₀ w.embedding L) p.val W hp s
    (complexFibreCartierGreenNormCoefficient C₀ w.embedding hSmooth P A hConnected
      p W j t hPrincipal x0 f 0) ^ 2 *
      (Real.exp (-2 * omega_rel.2 w) *
        ((actualRRFiniteSheafListPointCore C₀ hregular hdim w.embedding hSmooth
          P A hConnected omega_rel.1 omega_rel.1.support.toList p).inner v v).re) = 1 := by
  let L := (canonicalLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
  let e := (Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmega
  let Ψ := actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q
    W hW hRange
  let s := actualRRCanonicalDifferentialSection C hregular hdim hSmooth
    w omega_rel eOmega i a r k b h q W hW hRange f
  let H := complexFibreCartierGreenNormCoefficient C₀ w.embedding hSmooth P A hConnected
    p W j t hPrincipal x0 f 0
  let δ := deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C₀ w.embedding
    hSmooth p W j t hPrincipal x0 z f) 0
  let rho := ArithCoh.Faltings.Calculus.originalGreenCanonicalResidueLog
    C₀ w.embedding hSmooth P A hConnected p
  have hs : Ψ (e.hom.app W s) = KaehlerDifferential.D ℂ _ f := by
    dsimp only [s, actualRRCanonicalDifferentialSection]
    have he := ConcreteCategory.congr_hom (congrArg (fun u => u.app W) e.inv_hom_id)
      (Ψ.symm (KaehlerDifferential.D ℂ _ f))
    change Ψ (e.hom.app W (e.inv.app W _)) = _
    rw [show e.hom.app W (e.inv.app W (Ψ.symm (KaehlerDifferential.D ℂ _ f))) =
      Ψ.symm (KaehlerDifferential.D ℂ _ f) from he]
    exact Ψ.apply_symm_apply _
  have hn := hcanonical s
  rw [hs, complexFibrePrincipalChartKaehlerEvaluation_D] at hn
  have hj := ArithCoh.Faltings.Calculus.originalGreenCartierFirstJetResidue_exact
    C₀ w.embedding hSmooth P A hConnected p W j t hPrincipal x0 hzero f hker
  obtain ⟨hdet, _⟩ := complexFibrePrincipalOriginalFirstJetDet_cartier_basis
    C₀ w.embedding hSmooth p W j t hPrincipal x0 0 hzero f hker
  rw [hdet] at hj
  change H * ‖δ‖ = Real.exp rho at hj
  change H ^ 2 * _ = 1
  rw [hn]
  change H ^ 2 * (‖δ‖ * Real.exp (-rho)) ^ 2 = 1
  calc
    _ = (H * ‖δ‖ * Real.exp (-rho)) ^ 2 := by ring
    _ = (Real.exp rho * Real.exp (-rho)) ^ 2 := by rw [hj]
    _ = 1 := by rw [← Real.exp_add]; simp

end ArithCoh.Faltings.RiemannRochConstruction
