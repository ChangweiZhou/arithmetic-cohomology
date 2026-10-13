import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineIdealsCore
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInvertibleIdeal

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open nonZeroDivisors
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL original two point Cartier ideals admit
simultaneous regular generators on a common genuine
principal affine open around EVERY point of T. The
product defines the true original universal length-two
closed subscheme there, including the double diagonal. -/
theorem complexFibreOriginalOrderedCommonCartierChart_exists
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (x : complexFibreOriginalOrderedDoubleTotal C σ) :
    ∃ (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
      (a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)),
        x ∈ (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
        ∃ (t1 t2 : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a)),
          t1 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
          t2 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
          complexFibreOriginalOrderedAffineFirstIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t1} ∧
          complexFibreOriginalOrderedAffineSecondIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t2} ∧
          complexFibreOriginalOrderedAffineDoubleIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t1 * t2} ∧
          t1 * t2 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) := by
  let X := complexFibreOriginalOrderedDoubleTotal C σ
  let I1 := (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
  let I2 := (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
  obtain ⟨U1, a1, hx1, t1, ht1, hI1⟩ :=
    complexFibreOriginalOrderedFirstIdeal_isInvertible C σ hSmooth x
  obtain ⟨U2, a2, hx2, t2, ht2, hI2⟩ :=
    complexFibreOriginalOrderedSecondIdeal_isInvertible C σ hSmooth x
  let V1 : X.affineOpens := X.affineBasicOpen a1
  let V2 : X.affineOpens := X.affineBasicOpen a2
  -- Take ONE honest affine refinement of the intersection, rather than
  -- incorrectly treating a principal open of V1 as contained in V2.
  obtain ⟨Wopen, hWaff, hxW, hWin⟩ :=
    exists_isAffineOpen_mem_and_subset
      (show x ∈ V1.1 ⊓ V2.1 from ⟨hx1, hx2⟩)
  let W : X.affineOpens := ⟨Wopen, hWaff⟩
  have hW1 : W.1 ≤ V1.1 := hWin.trans inf_le_left
  have hW2 : W.1 ≤ V2.1 := hWin.trans inf_le_right
  let ρ1 := (X.presheaf.map (homOfLE hW1).op).hom
  let ρ2 := (X.presheaf.map (homOfLE hW2).op).hom
  let u1 : Γ(X,W.1) := ρ1 t1
  let u2 : Γ(X,W.1) := ρ2 t2
  have hu1 : u1 ∈ nonZeroDivisors Γ(X,W.1) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors V1 W hW1 ht1
  have hu2 : u2 ∈ nonZeroDivisors Γ(X,W.1) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors V2 W hW2 ht2
  have hF : I1.ideal W = Ideal.span {u1} := by
    rw [← I1.map_ideal hW1, hI1, Ideal.map_span, Set.image_singleton]
    rfl
  have hS : I2.ideal W = Ideal.span {u2} := by
    rw [← I2.map_ideal hW2, hI2, Ideal.map_span, Set.image_singleton]
    rfl
  have hD :
      (complexFibreOriginalOrderedDoubleIdeal C σ).ideal W =
        Ideal.span {u1 * u2} := by
    rw [complexFibreOriginalOrderedDoubleIdeal_affine, hF, hS,
      Ideal.span_singleton_mul_span_singleton]
  have hProd : u1 * u2 ∈ nonZeroDivisors Γ(X,W.1) :=
    mul_mem hu1 hu2
  -- A bona fide affine open is a basic open of itself using the unit 1.
  -- Thus the requested target shape is obtained without pretending
  -- the previously constructed X.basicOpen a is a subset of BOTH charts.
  have hBasic : X.basicOpen (1 : Γ(X,W.1)) = W.1 :=
    X.basicOpen_one
  have hAffineBasic :
      X.affineBasicOpen (1 : Γ(X,W.1)) = W := by
    apply Subtype.ext
    exact hBasic
  let HasEquations : X.affineOpens → Prop := fun V =>
    ∃ v1 v2 : Γ(X, V.1),
      v1 ∈ nonZeroDivisors Γ(X, V.1) ∧
      v2 ∈ nonZeroDivisors Γ(X, V.1) ∧
      I1.ideal V = Ideal.span {v1} ∧
      I2.ideal V = Ideal.span {v2} ∧
      (complexFibreOriginalOrderedDoubleIdeal C σ).ideal V =
        Ideal.span {v1 * v2} ∧
      v1 * v2 ∈ nonZeroDivisors Γ(X, V.1)
  have hEquations : HasEquations W :=
    ⟨u1, u2, hu1, hu2, hF, hS, hD, hProd⟩
  have hBasicEquations : HasEquations (X.affineBasicOpen (1 : Γ(X, W.1))) :=
    hAffineBasic.symm ▸ hEquations
  refine ⟨W, 1, ?_, ?_⟩
  · change x ∈ X.basicOpen (1 : Γ(X, W.1))
    rw [hBasic]
    exact hxW
  · exact hBasicEquations


end ArithCoh.Archimedean
