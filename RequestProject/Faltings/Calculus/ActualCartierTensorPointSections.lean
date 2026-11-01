import RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric

/-! Actual tensor point-section normalization for the independent-factor
Hermitian construction. Immediate consumer: genuine tensor norm product and
intrinsic native residue metric;no section comparison is an endpoint input. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointCoordinatesSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_section)

@[irreducible] private def sectionProductStatement {X : Scheme.{0}} (F G : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X))
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U)
    (aN : GeometricComplexPointFibre (sheafTensor F G) p ≃ₗ[ℂ] ℂ) : Prop :=
  ∀ (s : Γ(F,U)) (t : Γ(G,U)),
    aN (geometricComplexPointSection (sheafTensor F G) p U hr
      (sheafTensorSection F G U (s ⊗ₜ[Γ(X,U)] t))) =
    pointCoordinates% F p U pU hp A (geometricComplexPointSection F p U hr s) *
      pointCoordinates% G p U pU hp B (geometricComplexPointSection G p U hr t)

private theorem sectionProduct_of_tensor {X : Scheme.{0}} (F G : X.Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X))
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U)
    (aN : GeometricComplexPointFibre (sheafTensor F G) p ≃ₗ[ℂ] ℂ)
    (haN : aN = pointCoordinates% (sheafTensor F G) p U pU hp (tensorFrame hF hG A B)) :
    sectionProductStatement F G p U pU hp hr A B aN := by
  unfold sectionProductStatement
  intro s t
  rw [haN,pointCoordinatesSection% (sheafTensor F G) p U pU hp hr (tensorFrame hF hG A B),
    tensorFrame_tmul,map_mul,
    pointCoordinatesSection% F p U pU hp hr A,
    pointCoordinatesSection% G p U pU hp hr B]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (x : C.X)
  (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)

/-- SAME actual N point coordinate carries EVERY genuine tensor section to
the product of actual factor point coordinates. Its normalization follows
from actual constructor reduction,not a supplied compatibility premise. -/
def actualCartierTensorPointSectionCoordinate :=
  sectionProduct_of_tensor (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier)
    (omegaAdj_locallyRankOne C) (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier)
    ((q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (C.embedding ⁻¹ᵁ D.V)
    (IsOpenImmersion.lift (C.embedding ⁻¹ᵁ D.V).ι _ (by
      simpa using (show Set.range ((q.val ≫ (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (C.embedding ⁻¹ᵁ D.V : Set C.X) from by
          rintro _ ⟨y,rfl⟩
          exact ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val y).property))))
    (IsOpenImmersion.lift_fac _ _ _)
    (by rintro _ ⟨y,rfl⟩
        exact ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val y).property))
    ((omegaAdjFrame C D.j D.a).mono
      (le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha)))
    ((CanonicalCartierTensor.inverseCoordinates C E x).mono hCartier)
    (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier)
    rfl
end ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections
