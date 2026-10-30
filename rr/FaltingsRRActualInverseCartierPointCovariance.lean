import FaltingsRRActualCartierDualPointMetric
import FaltingsRRActualResidueFrameCovariance
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace InverseCartierPointCovariance
private def pointEvaluation {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) : Γ(X,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    (p.appLE U ⊤ (fun x _ => hr ⟨x,rfl⟩)).hom

private theorem section_smul {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) (r : Γ(X,U)) (s : Γ(F,U)) :
    geometricComplexPointSection F p U hr (r • s) =
      pointEvaluation p U hr r • geometricComplexPointSection F p U hr s := by
  let h : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let M := (Scheme.Modules.pullback p).obj F
  have hu := (η.val.app (op U)).hom.map_smul r s
  change η.app U (r • s) = @SMul.smul Γ(Spec (CommRingCat.of ℂ),p ⁻¹ᵁ U)
    Γ(M,p ⁻¹ᵁ U) inferInstance (p.app U r) (η.app U s) at hu
  have hm := Scheme.Modules.map_smul M (homOfLE h) (p.app U r) (η.app U s)
  change M.presheaf.map (homOfLE h).op (η.app U (r • s)) =
    @SMul.smul Γ(Spec (CommRingCat.of ℂ),⊤) Γ(M,⊤) inferInstance
      ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
        ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv (p.appLE U ⊤ h r)))
      (M.presheaf.map (homOfLE h).op (η.app U s))
  rw [hu,show (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
    ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv (p.appLE U ⊤ h r)) = p.appLE U ⊤ h r from
    ConcreteCategory.congr_hom (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv_hom_id _]
  exact hm

private theorem coordinate_section {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens) (hr : Set.range p ⊆ (U : Set X))
    (A : Γ(F,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (β : Γ(F,U)) (hβ : A β = 1)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ)
    (hc : c (geometricComplexPointSection F p U hr β) = 1) (s : Γ(F,U)) :
    c (geometricComplexPointSection F p U hr s) = pointEvaluation p U hr (A s) := by
  have hs : s = (A s) • β := by
    apply A.injective
    rw [map_smul,hβ,smul_eq_mul,mul_one]
  calc
    c (geometricComplexPointSection F p U hr s) =
        c (geometricComplexPointSection F p U hr ((A s) • β)) :=
      congrArg (fun z => c (geometricComplexPointSection F p U hr z)) hs
    _ = _ := by rw [section_smul,map_smul,hc,smul_eq_mul,mul_one]
end InverseCartierPointCovariance
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
section OneFrame
variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
local notation "F" => lineInverse (immersionIdealSheaf E.ι) E.cartier
local notation "p" => actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι

/-- Scalar evaluation through SAME original inverse-Cartier support point. -/
def actualInverseCartierPointEvaluation (W : C.X.Opens)
    (hr : Set.range p ⊆ (W : Set C.X)) : Γ(C.X,W) →+* ℂ :=
  InverseCartierPointCovariance.pointEvaluation p W hr

/-- On every actual smaller open,the SAME canonical inverse-to-dual point
coordinate evaluates the SAME inverse-frame section coefficient. -/
theorem actualInverseDualPointCoordinate_section (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k) (hr : Set.range p ⊆ (W : Set C.X))
    (s : Γ(F,W)) :
    actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV
      (geometricComplexPointSection F p W hr s) =
    actualInverseCartierPointEvaluation C E σ i W hr
      ((actualResidueInverseCoordinates C E k).e W hW s) := by
  let A := actualResidueInverseCoordinates C E k
  let U := actualResidueFrameOpen C E k
  let β := (A.e W hW).symm 1
  have hres : (F).presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) = β := by
    simpa only [resO,map_one] using ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(C.X,U))
  have hpoint : geometricComplexPointSection F p W hr β =
      actualHorizontalCartierInversePointUnit C E σ i k V hV := by
    rw [← hres]
    exact geometricComplexPointSection_restrict F p U W hW hr _
  apply InverseCartierPointCovariance.coordinate_section F p W hr (A.e W hW) β
    (LinearEquiv.apply_symm_apply _ _) (actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV)
  rw [hpoint]
  exact actualHorizontalCartierInverseDualPointCoordinate_unit C E σ i k V hV
include V hV in
private theorem inversePoint_cover_range : Set.range p ⊆ (actualResidueFrameOpen C E k : Set C.X) := by
  letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
    actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  rintro _ ⟨x,rfl⟩
  exact actualHorizontalResidueDivisorPoint_range_open C E σ i
    (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) ⟨x,rfl⟩

theorem actualInversePointUnit_restrict (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k) (hr : Set.range p ⊆ (W : Set C.X)) :
    geometricComplexPointSection F p W hr (((actualResidueInverseCoordinates C E k).e W hW).symm 1) =
      actualHorizontalCartierInversePointUnit C E σ i k V hV := by
  let A := actualResidueInverseCoordinates C E k
  let U := actualResidueFrameOpen C E k
  have hres : (F).presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) = (A.e W hW).symm 1 := by
    simpa only [resO,map_one] using ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(C.X,U))
  rw [← hres]
  exact geometricComplexPointSection_restrict F p U W hW hr _
/-- Actual scalar evaluation respects restriction through SAME point map. -/
theorem actualInverseCartierPointEvaluation_restrict (U W : C.X.Opens) (hWU : W ≤ U)
    (hr : Set.range p ⊆ (W : Set C.X)) (u : Γ(C.X,U)) :
    actualInverseCartierPointEvaluation C E σ i W hr
      (C.X.presheaf.map (homOfLE hWU).op u) =
    actualInverseCartierPointEvaluation C E σ i U (fun _ hx => hWU (hr hx)) u := by
  let h : ⊤ ≤ (p) ⁻¹ᵁ W := fun x _ => hr ⟨x,rfl⟩
  have hn := ConcreteCategory.congr_hom ((p).map_appLE h (homOfLE hWU).op) u
  exact congrArg (fun a => (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv a) hn

end OneFrame

local notation "F" => lineInverse (immersionIdealSheaf E.ι) E.cartier
local notation "p" => actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
variable (k₁ k₂ : actualResidueFrameIndex C)
  (V₁ V₂ : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV₁ : C.embedding ⁻¹ᵁ V₁.1 ≤ actualResidueFrameOpen C E k₁)
  (hV₂ : C.embedding ⁻¹ᵁ V₂.1 ≤ actualResidueFrameOpen C E k₂)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V₁.1)]
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V₂.1)]

/-- EVERY genuine original inverse-point vector changes coordinate by
literal evaluation of the TRUE original inverse-frame transition. Both
point maps and both frame-unit normalizations are produced. -/
theorem actualInverseDualPointCoordinate_transition
    (v : GeometricComplexPointFibre F p) :
    let U := actualResidueFrameOpen C E k₁ ⊓ actualResidueFrameOpen C E k₂
    let hr : Set.range p ⊆ (U : Set C.X) := fun _ hx =>
      ⟨inversePoint_cover_range C E σ i k₁ V₁ hV₁ hx,inversePoint_cover_range C E σ i k₂ V₂ hV₂ hx⟩
    actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁ v =
      actualInverseCartierPointEvaluation C E σ i U hr
        (lineTransition (actualResidueInverseCoordinates C E k₁)
          (actualResidueInverseCoordinates C E k₂) U inf_le_left inf_le_right) *
      actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v := by
  let U := actualResidueFrameOpen C E k₁ ⊓ actualResidueFrameOpen C E k₂
  let hr : Set.range p ⊆ (U : Set C.X) := fun _ hx =>
    ⟨inversePoint_cover_range C E σ i k₁ V₁ hV₁ hx,inversePoint_cover_range C E σ i k₂ V₂ hV₂ hx⟩
  let c₁ := actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁
  let c₂ := actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂
  let v₂ := actualHorizontalCartierInversePointUnit C E σ i k₂ V₂ hV₂
  have hv₂ : c₂ v₂ = 1 := actualHorizontalCartierInverseDualPointCoordinate_unit C E σ i k₂ V₂ hV₂
  have hunit : geometricComplexPointSection F p U hr
      (((actualResidueInverseCoordinates C E k₂).e U inf_le_right).symm 1) = v₂ :=
    actualInversePointUnit_restrict C E σ i k₂ V₂ hV₂ U inf_le_right hr
  have hc : c₁ v₂ = actualInverseCartierPointEvaluation C E σ i U hr
      (lineTransition (actualResidueInverseCoordinates C E k₁)
        (actualResidueInverseCoordinates C E k₂) U inf_le_left inf_le_right) := by
    rw [← hunit]
    exact actualInverseDualPointCoordinate_section C E σ i k₁ V₁ hV₁ U inf_le_left hr _
  have hv : v = (c₂ v) • v₂ := by
    apply c₂.injective
    rw [map_smul,hv₂,smul_eq_mul,mul_one]
  change c₁ v = _ * c₂ v
  calc
    c₁ v = c₁ ((c₂ v) • v₂) := congrArg c₁ hv
    _ = _ := by rw [map_smul,hc,smul_eq_mul];exact mul_comm _ _


/-- The original Cartier multiplier acts on EVERY inverse-point coordinate
in the inverse-frame direction. Its scalar is actual scheme evaluation,
not an independently chosen transition or norm comparison. -/
theorem actualInverseDualPointCoordinate_Cartier
    (v : GeometricComplexPointFibre F p) :
    let U := actualResidueFrameOpen C E k₁ ⊓ actualResidueFrameOpen C E k₂
    let hr : Set.range p ⊆ (U : Set C.X) := fun _ hx =>
      ⟨inversePoint_cover_range C E σ i k₁ V₁ hV₁ hx,inversePoint_cover_range C E σ i k₂ V₂ hV₂ hx⟩
    actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v =
      actualInverseCartierPointEvaluation C E σ i U hr
        (actualResidueCartierTransition C E k₁.2.2 k₂.2.2 U
          (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) *
      actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁ v := by
  let U := actualResidueFrameOpen C E k₁ ⊓ actualResidueFrameOpen C E k₂
  let hr : Set.range p ⊆ (U : Set C.X) := fun _ hx =>
    ⟨inversePoint_cover_range C E σ i k₁ V₁ hV₁ hx,inversePoint_cover_range C E σ i k₂ V₂ hV₂ hx⟩
  let ε := actualInverseCartierPointEvaluation C E σ i U hr
  let A₁ := lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k₁.2.2
  let A₂ := lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k₂.2.2
  let h₁ : U ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier k₁.2.2 := inf_le_left.trans inf_le_right
  let h₂ : U ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier k₂.2.2 := inf_le_right.trans inf_le_right
  let u := lineTransition A₁ A₂ U h₁ h₂
  let ui := lineTransition A₂ A₁ U h₂ h₁
  have hprod : u * ui = 1 := by
    have h := lineTransition_apply A₁ A₂ U h₁ h₂ ((A₁.e U h₁).symm 1)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hmul : ε u * ε ui = 1 := by rw [← map_mul,hprod,map_one]
  have ht := actualInverseDualPointCoordinate_transition C E σ i k₁ k₂ V₁ V₂ hV₁ hV₂ v
  dsimp only at ht
  rw [actualResidueInverseCoordinates_transition] at ht
  change actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁ v =
    ε ui * actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v at ht
  change actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v =
    ε u * actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁ v
  calc
    _ = 1 * actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v := (one_mul _).symm
    _ = (ε u * ε ui) * actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂ v := by rw [hmul]
    _ = _ := by rw [mul_assoc,← ht]

/-- The actual Cartier frame-change coefficient cannot vanish at support. -/
theorem actualInverseCartierPointTransition_ne_zero :
    let U := actualResidueFrameOpen C E k₁ ⊓ actualResidueFrameOpen C E k₂
    let hr : Set.range p ⊆ (U : Set C.X) := fun _ hx =>
      ⟨inversePoint_cover_range C E σ i k₁ V₁ hV₁ hx,inversePoint_cover_range C E σ i k₂ V₂ hV₂ hx⟩
    actualInverseCartierPointEvaluation C E σ i U hr
      (actualResidueCartierTransition C E k₁.2.2 k₂.2.2 U
        (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) ≠ 0 := by
  let v₁ := actualHorizontalCartierInversePointUnit C E σ i k₁ V₁ hV₁
  have hc₁ := actualHorizontalCartierInverseDualPointCoordinate_unit C E σ i k₁ V₁ hV₁
  have h := actualInverseDualPointCoordinate_Cartier C E σ i k₁ k₂ V₁ V₂ hV₁ hV₂ v₁
  dsimp only at h ⊢
  intro hz
  rw [hz,zero_mul] at h
  have hv : v₁ = 0 := (actualHorizontalCartierInverseDualPointCoordinate C E σ i k₂ V₂ hV₂).injective
    (h.trans (map_zero _).symm)
  have hone := congrArg (actualHorizontalCartierInverseDualPointCoordinate C E σ i k₁ V₁ hV₁) hv
  rw [hc₁,map_zero] at hone
  exact one_ne_zero hone
end ArithCoh.Faltings.RiemannRochConstruction
