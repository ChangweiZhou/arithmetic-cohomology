import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFrameInclusion
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorTransitionEvaluationFramed

/-!
# Same-point evaluation of the direct global family inner equations

Both literal inner inclusion coefficients are restricted to an arbitrary
smaller open and evaluated by the same actual pair-point lift. The moving
coefficient uses the actual tensor lift and diagonal inclusion comparison.
The fixed coefficient uses the same first-projection point, lifted to the
accepted zero-frame domain. The values are z-a and z, including at z=0.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

private theorem evaluation_topIso_inv {X : Scheme.{0}} (U : X.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE] <;> rfl

/-- The two section maps agree because the underlying lifted points agree. -/
private theorem movingSamePoint_sectionMap {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] (W : X.Opens) (U V : Y.Opens)
    (hU : U ≤ j ''ᵁ W) (hV : V ≤ U)
    (Q : Spec (CommRingCat.of ℂ) ⟶ V.toScheme)
    (L : Spec (CommRingCat.of ℂ) ⟶ W.toScheme)
    (h : Q ≫ V.ι = L ≫ W.ι ≫ j) :
    Y.presheaf.map (homOfLE hU).op ≫ Y.presheaf.map (homOfLE hV).op ≫
        V.topIso.inv ≫ Q.appTop =
      (j.appIso W).hom ≫ W.topIso.inv ≫ L.appTop := by
  have hQ : Q.appTop = Q.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE Q
  have hL : L.appTop = L.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE L
  rw [evaluation_topIso_inv, evaluation_topIso_inv, Scheme.Hom.appIso_hom', hQ, hL]
  simp only [← Category.assoc, ← Functor.map_comp, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_comp_appLE]
  simp only [h, Category.assoc]

/-- The actual first-projection pullback is evaluated at that same first point. -/
private theorem fixedSamePoint_sectionMap {X Y : Scheme.{0}} (f : Y ⟶ X)
    (B G : X.Opens) (hBG : B ≤ G) (D U V : Y.Opens)
    (hD : D ≤ f ⁻¹ᵁ B) (hU : U ≤ D) (hV : V ≤ U)
    (Q : Spec (CommRingCat.of ℂ) ⟶ V.toScheme)
    (Q₀ : Spec (CommRingCat.of ℂ) ⟶ G.toScheme)
    (h : Q₀ ≫ G.ι = Q ≫ V.ι ≫ f) :
    X.presheaf.map (homOfLE hBG).op ≫ f.appLE B D hD ≫
        Y.presheaf.map (homOfLE hU).op ≫ Y.presheaf.map (homOfLE hV).op ≫
        V.topIso.inv ≫ Q.appTop = G.topIso.inv ≫ Q₀.appTop := by
  have hQ : Q.appTop = Q.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE Q
  have hQ₀ : Q₀.appTop = Q₀.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE Q₀
  rw [evaluation_topIso_inv, evaluation_topIso_inv, hQ, hQ₀]
  simp only [← Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_comp_appLE]
  simp only [h, Category.assoc]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => complexFibre C σ
local notation "T" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))
local notation "π₁" => oneGraphFirst (complexFibreMap C σ)
attribute [local instance] sliceSectionAlgebra

/-- The moving coefficient at any actual smaller-open lift is z-a. -/
theorem originalGlobalMovingFrame_pointEvaluation
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (z a : ℂ) (V : (Y).Opens)
    (hV : V ≤ originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (Q : Spec (CommRingCat.of ℂ) ⟶ V.toScheme)
    (hQ : Q ≫ V.ι = originalDivisorPairPoint C σ
      (originalChartPoint C σ hSmooth p z) (originalChartPoint C σ hSmooth p a))
    (L : Spec (CommRingCat.of ℂ) ⟶ ((T).basicOpen v).toScheme)
    (hL : L ≫ ((T).basicOpen v).ι = productPoint C σ hSmooth p (z, a))
    (hz : z ∈ (d).chart.target) (ha : a ∈ (d).chart.target) :
    (V.topIso.inv ≫ Q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
      ((Y).presheaf.map (homOfLE hV).op
        ((J).toModulesι.app
          (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
          (originalGlobalMovingFrame C σ hSmooth p ((T).basicOpen v) τ))) = z - a := by
  let W := (T).basicOpen v
  let U := originalGlobalDivisorInnerOpen C σ hSmooth p W
  let s := (J).toModulesι.app (tensorToOneGraph C σ hSmooth p ''ᵁ W)
    (originalGlobalDiagonalFrame C σ hSmooth p W τ)
  have hsame : Q ≫ V.ι = L ≫ W.ι ≫ tensorToOneGraph C σ hSmooth p := by
    rw [← Category.assoc, hL, productPoint_toOneGraph]
    exact hQ
  have hmap := movingSamePoint_sectionMap (tensorToOneGraph C σ hSmooth p) W U V
    (originalGlobalDivisorInnerOpen_le C σ hSmooth p W) hV Q L hsame
  rw [originalGlobalMovingFrame_inclusion]
  change (((Y).presheaf.map
      (homOfLE (originalGlobalDivisorInnerOpen_le C σ hSmooth p W)).op ≫
      (Y).presheaf.map (homOfLE hV).op ≫ V.topIso.inv ≫ Q.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s) = z - a
  have hev := congrArg
    (fun k : Γ(Y, tensorToOneGraph C σ hSmooth p ''ᵁ W) ⟶
        Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      (k ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s) hmap
  refine hev.trans ?_
  change (W.topIso.inv ≫ L.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
    (((tensorToOneGraph C σ hSmooth p).appIso W).hom s) = z - a
  rw [originalGlobalDiagonalFrame_inclusion C σ hSmooth p W τ, hι]
  let LP : AffineSchemePoint (tensorStructure C σ hSmooth p) W :=
    ⟨L, by
      rw [← Category.assoc, hL]
      exact productPoint_over C σ hSmooth p (z, a)⟩
  change AffineSchemePoint.sectionEvaluation (tensorStructure C σ hSmooth p) LP
    (affineSectionRestriction (show W ≤ ⊤ from le_top)
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))) = z - a
  have hrestriction :
      AffineSchemePoint.sectionEvaluation (tensorStructure C σ hSmooth p) LP
        (affineSectionRestriction (show W ≤ ⊤ from le_top)
          (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))) =
        evaluationGlobal C σ hSmooth p (z, a)
          (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) :=
    evaluation_restriction C σ hSmooth p LP (z, a) hL
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))
  rw [hrestriction, evaluationGlobal_tensorGlobalSection]
  exact evaluationTensor_diagonalEquation C σ hSmooth p hz ha

/-- The fixed coefficient at the same lift is z, including at the zero point. -/
theorem originalGlobalFixedFrame_pointEvaluation
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (z a : ℂ) (V : (Y).Opens)
    (hV : V ≤ originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (Q : Spec (CommRingCat.of ℂ) ⟶ V.toScheme)
    (hQ : Q ≫ V.ι = originalDivisorPairPoint C σ
      (originalChartPoint C σ hSmooth p z) (originalChartPoint C σ hSmooth p a))
    (h0 : 0 ∈ (d).chart.target) (hz : z ∈ (d).chart.target) :
    (V.topIso.inv ≫ Q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
      ((Y).presheaf.map (homOfLE hV).op
        ((originalPulledInclusion π₁ p.val.ker.toModulesι).app
          (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
          (originalGlobalFixedFrame C σ hSmooth p ((T).basicOpen v) τ hτ))) = z := by
  let W := (T).basicOpen v
  let U := originalGlobalDivisorInnerOpen C σ hSmooth p W
  let B := directFixedBaseOpen C σ hSmooth p W
  let D := directFixedFrameOpen C σ hSmooth p W
  let G := pointIdealGlobalFrameOpen C σ hSmooth p 0 W
  let q : Spec (CommRingCat.of ℂ) ⟶ X := Q ≫ V.ι ≫ π₁
  have hq : q = (originalChartPoint C σ hSmooth p z).val := by
    dsimp only [q]
    rw [← Category.assoc, hQ, originalDivisorPairPoint_first]
  have hqOver : q ≫ complexFibreMap C σ = 𝟙 _ := by
    rw [hq]
    exact (originalChartPoint C σ hSmooth p z).property
  have hqB : q default ∈ B := by
    have hm : (Q ≫ V.ι) default ∈ D :=
      (hV.trans (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W))
        (Q default).property
    exact directFixedFrameOpen_le C σ hSmooth p W hm
  obtain ⟨QB, hQB⟩ := exists_affineSchemePoint_of_mem
    (complexFibreMap C σ) B q hqOver hqB
  have hBG : B ≤ G := inf_le_right
  let Q₀ : ComplexFibreAffinePoint C σ G :=
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) hBG QB
  have hQ₀q : Q₀.val ≫ G.ι = q :=
    (AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ) hBG QB).trans hQB
  have hQ₀ : Q₀.val ≫ G.ι = (originalChartPoint C σ hSmooth p z).val :=
    hQ₀q.trans hq
  let s₀ := (originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app G
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)
  have hmap := fixedSamePoint_sectionMap π₁ B G hBG D U V
    (directFixedFrameOpen_le C σ hSmooth p W)
    (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W) hV Q Q₀.val hQ₀q
  rw [originalGlobalFixedFrame_inclusion C σ hSmooth p h0 W τ hτ,
    directFixedBaseFrame_inclusion_zero C σ hSmooth p h0 W τ hτ]
  change (((X).presheaf.map (homOfLE hBG).op ≫
      (π₁).appLE B D (directFixedFrameOpen_le C σ hSmooth p W) ≫
      (Y).presheaf.map
        (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)).op ≫
      (Y).presheaf.map (homOfLE hV).op ≫ V.topIso.inv ≫ Q.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s₀) = z
  have hev := congrArg
    (fun k : Γ(X, G) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      (k ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s₀) hmap
  refine hev.trans ?_
  change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q₀ s₀ = z
  simpa only [sub_zero] using
    originalPointGlobalFrame_samePoint_evaluation C σ hSmooth p 0 z h0 hz
      b v τ hτ hι Q₀ hQ₀

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
