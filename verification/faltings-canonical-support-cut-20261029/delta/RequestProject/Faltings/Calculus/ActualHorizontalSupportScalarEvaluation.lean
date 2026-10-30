import RequestProject.Faltings.Calculus.ActualHorizontalSupportCanonicalMetric
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.SupportPointScalar
private def pointScalar {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) : Γ(X,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    (p.appLE U ⊤ (fun x _ => hr ⟨x,rfl⟩)).hom

private theorem pointScalar_comp {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : Y.Opens)
    (hr : Set.range (p ≫ f) ⊆ (U : Set Y)) (s : Γ(Y,U)) :
    pointScalar (p ≫ f) U hr s =
      pointScalar p (f ⁻¹ᵁ U) (fun _ hx => hr (by obtain ⟨x,rfl⟩ := hx; exact ⟨x,rfl⟩))
        (f.app U s) := by
  unfold pointScalar
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((p ≫ f).appLE U ⊤ _ s) = _
  rw [Scheme.Hom.comp_appLE]
  rfl

private theorem pointScalar_restrict {X : Scheme.{0}}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U V : X.Opens) (hUV : U ≤ V)
    (hrU : Set.range p ⊆ (U : Set X)) (hrV : Set.range p ⊆ (V : Set X)) (s : Γ(X,V)) :
    pointScalar p U hrU (X.presheaf.map (homOfLE hUV).op s) = pointScalar p V hrV s := by
  let ht : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hrU ⟨x,rfl⟩
  have h := ConcreteCategory.congr_hom (p.map_appLE ht (homOfLE hUV).op) s
  exact congrArg (fun a => (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv a) h

private theorem pointScalar_congr {X : Scheme.{0}}
    (p q : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p = q)
    (U : X.Opens) (hrp : Set.range p ⊆ (U : Set X))
    (hrq : Set.range q ⊆ (U : Set X)) (s : Γ(X,U)) :
    pointScalar p U hrp s = pointScalar q U hrq s := by
  subst q
  rfl

private theorem pointScalar_square {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hp : p ≫ f = q ≫ g) (U : Z.Opens)
    (hrp : Set.range (p ≫ f) ⊆ (U : Set Z))
    (hrq : Set.range (q ≫ g) ⊆ (U : Set Z)) (s : Γ(Z,U)) :
    pointScalar p (f ⁻¹ᵁ U) (fun _ hx => hrp (by obtain ⟨x,rfl⟩ := hx;exact ⟨x,rfl⟩)) (f.app U s) =
    pointScalar q (g ⁻¹ᵁ U) (fun _ hx => hrq (by obtain ⟨x,rfl⟩ := hx;exact ⟨x,rfl⟩)) (g.app U s) :=
  (pointScalar_comp f p U hrp s).symm.trans
    ((pointScalar_congr _ _ hp U hrp hrq s).trans (pointScalar_comp g q U hrq s))


local macro "originalEvaluation%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointEvaluation_original)
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (D : AdjunctionChart C σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈
    Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)

/-- Actual ambient-section evaluation through the produced horizontal support
square;this identifies complex and E-valued ORIGINAL scalars,not chosen coordinates. -/
theorem actualHorizontalSupport_ambient_evaluation
    (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,D.V)) :
    originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
      (HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm)
      (ambientToFibre C σ D.V ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r) =
    pointScalar (actualHorizontalResidueDivisorPoint C E σ i)
      ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V)
      (by
        rintro _ ⟨z,rfl⟩
        have hp := HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square C E σ hSmooth i D g hm
        have hv := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ C.X => C.embedding (f z)) hp
        change C.embedding ((actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) z) ∈ D.V
        apply (congrArg (fun y : ArithCoh.Projective.space (𝓞 K) C.dimension => y ∈ D.V) hv).mpr
        exact (((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
          ((HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm).val z).property))
      ((E.ι ≫ C.embedding).app D.V r) := by
  let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
  let W := C.embedding ⁻¹ᵁ D.V
  let q := HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm
  let p := q.val ≫ U.ι
  let pe := actualHorizontalResidueDivisorPoint C E σ i
  have hp : pe ≫ E.ι = p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ :=
    HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square C E σ hSmooth i D g hm
  have hrU : Set.range p ⊆ (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩;exact (q.val z).property
  have hrW : Set.range (p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (W : Set C.X) := by
    rintro _ ⟨z,rfl⟩
    exact ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val z).property)
  have hrE : Set.range (pe ≫ E.ι) ⊆ (W : Set C.X) := by rw [hp];exact hrW
  have hrB : Set.range p ⊆ (fibreOpen C σ D.V : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩
    exact ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) ((q.val z).property)
  have hOrig := originalEvaluation% (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (ambientToFibre C σ D.V ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r)
  change pointScalar p U hrU _ = _ at hOrig
  have hs := pointScalar_square E.ι (complexFibreι C.toProjectiveFlatRelativeCurve σ) pe p hp W hrE hrW
    (C.embedding.app D.V r)
  have hres := pointScalar_restrict p U (fibreOpen C σ D.V)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) hrU hrB
    ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app W (C.embedding.app D.V r))
  exact hOrig.symm.trans (hres.trans hs.symm)

end ArithCoh.Faltings.RiemannRochConstruction.SupportPointScalar
