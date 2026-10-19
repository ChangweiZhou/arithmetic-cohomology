import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdealUniformFrame
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorInnerCoordinate
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterMembership
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLogCocycle
import RequestProject.Archimedean.ComplexFibrePointLineTransitions

/-!
# The original global point-divisor transition on the physical annulus

The coordinate below belongs to the actual global `O(q-p)` on the original
complex fibre. It is evaluated through a genuine overlap point. The literal
original ideal inclusions are normalized by the same sliced diagonal frame,
and their scalar values are `z-q` and `z`. The annular existence endpoint
constructs all frames, memberships, and point lifts from one uniform disk.
No global Picard classification or arbitrary analytification is asserted.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

private theorem sectionEvaluation_appLE {Z : Scheme.{0}}
    (f : Z ⟶ Spec (CommRingCat.of ℂ)) {U : Z.Opens}
    (Q : AffineSchemePoint f U) :
    U.topIso.inv ≫ Q.val.appTop =
      (Q.val ≫ U.ι).appLE U ⊤ (by
        intro x _
        exact (Q.val x).property) := by
  have hU : U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE] <;> rfl
  have hQ : Q.val.appTop = Q.val.appLE ⊤ ⊤ le_rfl :=
    Scheme.Hom.app_eq_appLE Q.val
  rw [hU, hQ, Scheme.Hom.appLE_comp_appLE]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
attribute [local instance] sliceSectionAlgebra

/-- Membership in the original image open recovers membership of the same
actual affine evaluation point in the sliced frame open. -/
private theorem pointIdealFrameOpen_mem_of_global (a z : ℂ) (W : (X).Opens)
    (hz : (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealGlobalFrameOpen C σ hSmooth p a W) :
    evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W := by
  have he : evaluationSpec C σ hSmooth p z ≫ (d).isAffineOpen.fromSpec =
      (originalChartPoint C σ hSmooth p z).val :=
    (evaluationSpec_fromSpec C σ hSmooth p z).trans
      (originalChartPoint_val C σ hSmooth p z).symm
  have hm : (d).isAffineOpen.fromSpec (evaluationSpec C σ hSmooth p z default) ∈
      pointIdealGlobalFrameOpen C σ hSmooth p a W := by
    change (evaluationSpec C σ hSmooth p z ≫ (d).isAffineOpen.fromSpec) default ∈ _
    rw [he]
    exact hz
  change (d).isAffineOpen.fromSpec (evaluationSpec C σ hSmooth p z default) ∈
    (d).isAffineOpen.fromSpec ''ᵁ
      ((pointIdealFrameOpen C σ hSmooth p a W).ι ''ᵁ ⊤) at hm
  have hi := (d).isAffineOpen.fromSpec.apply_mem_image_iff.mp hm
  simpa only [Scheme.Opens.ι_image_top] using hi

/-- The actual original global inclusion evaluates to `z-a`. Both open
restriction maps and the lifted point are compared through their scheme maps. -/
theorem originalPointGlobalFrame_samePoint_evaluation (a z : ℂ)
    (ha : a ∈ (d).chart.target) (hz : z ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealGlobalFrameOpen C σ hSmooth p a ((X).basicOpen v)))
    (hQ : Q.val ≫ (pointIdealGlobalFrameOpen C σ hSmooth p a ((X).basicOpen v)).ι =
      (originalChartPoint C σ hSmooth p z).val) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
        (pointIdealGlobalFrameOpen C σ hSmooth p a ((X).basicOpen v))
        (originalPointGlobalFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)) = z - a := by
  let U := pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)
  let G := pointIdealGlobalFrameOpen C σ hSmooth p a ((X).basicOpen v)
  have hzG : (originalChartPoint C σ hSmooth p z).val default ∈ G := by
    rw [← hQ, Scheme.Hom.comp_apply]
    exact (Q.val default).property
  have hzU := pointIdealFrameOpen_mem_of_global C σ hSmooth p a z
    ((X).basicOpen v) hzG
  let L := pointIdealFramePoint C σ hSmooth p a z ((X).basicOpen v) hzU
  have hL : L.val ≫ U.ι ≫ (d).isAffineOpen.fromSpec =
      (originalChartPoint C σ hSmooth p z).val := by
    rw [← Category.assoc, pointIdealFramePoint_comp, evaluationSpec_fromSpec,
      originalChartPoint_val]
  have hLapp : L.val.appTop = L.val.appLE ⊤ ⊤ le_rfl :=
    Scheme.Hom.app_eq_appLE L.val
  have he : G.topIso.inv ≫ Q.val.appTop =
      ((d).isAffineOpen.fromSpec.appIso (U.ι ''ᵁ ⊤)).hom ≫
        (U.ι.appIso ⊤).hom ≫ L.val.appTop := by
    rw [sectionEvaluation_appLE]
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', hLapp,
      ← Category.assoc, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    change Q.val ≫ G.ι = (originalChartPoint C σ hSmooth p z).val at hQ
    simp only [hQ, hL]
    rfl
  have hev := congrArg (fun r : Γ(complexFibre C σ, G) ⟶
      Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      (r ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
        ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app G
          (originalPointGlobalFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ))) he
  change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q _ = _ at hev
  refine hev.trans ?_
  change pointIdealFrameEvaluation C σ hSmooth p a z ((X).basicOpen v) hzU
      ((U.ι.appIso ⊤).hom
        (((d).isAffineOpen.fromSpec.appIso (U.ι ''ᵁ ⊤)).hom
          ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app G
            (originalPointGlobalFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)))) = z - a
  exact originalPointGlobalFrame_evaluation C σ hSmooth p a z ha hz b v τ hτ hι hzU

/-- The actual scalar coordinate of the actual original outer section in
the constructed moving-dual/fixed-ideal frame, at a genuine overlap point. -/
def originalPointDivisorTransitionValue (a : ℂ)
    (ha : a ∈ (d).chart.target) (h0 : 0 ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealCommonFrameOpen C σ hSmooth p a W ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))) : ℂ :=
  AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q
    (originalPointDivisorInnerCoordinate C σ hSmooth p (originalChartPoint C σ hSmooth p a)
      (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
      (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
      (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ)
      (originalFixedCommonFrame_isFrame C σ hSmooth p a h0 W τ hτ))

/-- The literal moving inclusion, restricted to the actual divisor overlap,
evaluates at the same original point to `z-a`. -/
private theorem originalPointCommonFrame_overlap_evaluation
    (a z : ℂ) (ha : a ∈ (d).chart.target) (hz : z ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)))
    (hQ : Q.val ≫
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι =
      (originalChartPoint C σ hSmooth p z).val)
    : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q
        ((complexFibre C σ).presheaf.map
          (homOfLE (show (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
            originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)) ≤
              pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v)
            from inf_le_left)).op
          ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
            (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v))
            (originalPointCommonFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ))) =
        z - a := by
  let W := (X).basicOpen v
  let U := pointIdealCommonFrameOpen C σ hSmooth p a W
  let V := U ⊓ originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  let s := originalPointCommonFrame C σ hSmooth p a ha W τ hτ
  let φ : Γ(complexFibre C σ, V) →+* ℂ :=
    (V.topIso.inv ≫ Q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  let QU : ComplexFibreAffinePoint C σ U :=
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) inf_le_left Q
  let Qa : ComplexFibreAffinePoint C σ (pointIdealGlobalFrameOpen C σ hSmooth p a W) :=
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) inf_le_left QU
  have hQU : QU.val ≫ U.ι = Q.val ≫ V.ι :=
    AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ)
      (show V ≤ U from inf_le_left) Q
  have hQa : Qa.val ≫ (pointIdealGlobalFrameOpen C σ hSmooth p a W).ι =
      (originalChartPoint C σ hSmooth p z).val := by
    have hQaU : Qa.val ≫ (pointIdealGlobalFrameOpen C σ hSmooth p a W).ι =
        QU.val ≫ U.ι :=
      AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ)
        (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p a W from inf_le_left) QU
    exact hQaU.trans (hQU.trans hQ)
  have hna := ConcreteCategory.congr_hom
    ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.mapPresheaf.naturality
      (homOfLE (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p a W
        from inf_le_left)).op)
    (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ)
  change (originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app U s =
    (complexFibre C σ).presheaf.map (homOfLE inf_le_left).op
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
        (pointIdealGlobalFrameOpen C σ hSmooth p a W)
        (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ)) at hna
  have hm : φ ((complexFibre C σ).presheaf.map
      (homOfLE (show V ≤ U from inf_le_left)).op
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app U s)) = z - a := by
    change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q
      (affineSectionRestriction inf_le_left
        ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app U s)) = _
    rw [← AffineSchemePoint.sectionEvaluation_mapOfLE, hna]
    change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) QU
      (affineSectionRestriction inf_le_left
        ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
          (pointIdealGlobalFrameOpen C σ hSmooth p a W)
          (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ))) = _
    exact (AffineSchemePoint.sectionEvaluation_mapOfLE (complexFibreMap C σ)
      (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p a W from inf_le_left) QU
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
        (pointIdealGlobalFrameOpen C σ hSmooth p a W)
        (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ))).symm.trans
      (originalPointGlobalFrame_samePoint_evaluation C σ hSmooth p a z ha hz b v τ hτ hι Qa hQa)
  exact hm

/-- The literal centered fixed inclusion, restricted to the same actual
divisor overlap, evaluates at the same original point to `z`. -/
private theorem originalFixedCommonFrame_overlap_evaluation
    (a z : ℂ) (hz : z ∈ (d).chart.target) (h0 : 0 ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)))
    (hQ : Q.val ≫
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι =
      (originalChartPoint C σ hSmooth p z).val)
    : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q
        ((complexFibre C σ).presheaf.map
          (homOfLE (show (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
            originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)) ≤
              pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v)
            from inf_le_left)).op
          (p.val.ker.toModulesι.app
            (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v))
            (originalFixedCommonFrame C σ hSmooth p a h0 ((X).basicOpen v) τ hτ))) =
        z := by
  let W := (X).basicOpen v
  let U := pointIdealCommonFrameOpen C σ hSmooth p a W
  let V := U ⊓ originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  let t := originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ
  let φ : Γ(complexFibre C σ, V) →+* ℂ :=
    (V.topIso.inv ≫ Q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  let QU : ComplexFibreAffinePoint C σ U :=
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) inf_le_left Q
  let Q0 : ComplexFibreAffinePoint C σ (pointIdealGlobalFrameOpen C σ hSmooth p 0 W) :=
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) inf_le_right QU
  have hQU : QU.val ≫ U.ι = Q.val ≫ V.ι :=
    AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ)
      (show V ≤ U from inf_le_left) Q
  have hQ0 : Q0.val ≫ (pointIdealGlobalFrameOpen C σ hSmooth p 0 W).ι =
      (originalChartPoint C σ hSmooth p z).val := by
    have hQ0U : Q0.val ≫ (pointIdealGlobalFrameOpen C σ hSmooth p 0 W).ι =
        QU.val ≫ U.ι :=
      AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ)
        (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right) QU
    exact hQ0U.trans (hQU.trans hQ)
  have hnt : p.val.ker.toModulesι.app U t =
      (originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app U
        ((originalChartPoint C σ hSmooth p 0).val.ker.toModules.presheaf.map
          (homOfLE (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p 0 W
            from inf_le_right)).op
          (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) :=
    originalFixedCommonFrame_inclusion C σ hSmooth p a h0 W τ hτ
  have hn0 := ConcreteCategory.congr_hom
    ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.mapPresheaf.naturality
      (homOfLE (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p 0 W
        from inf_le_right)).op)
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)
  change (originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app U
      ((originalChartPoint C σ hSmooth p 0).val.ker.toModules.presheaf.map
        (homOfLE inf_le_right).op (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) =
    (complexFibre C σ).presheaf.map (homOfLE inf_le_right).op
      ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
        (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
        (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) at hn0
  have hf : φ ((complexFibre C σ).presheaf.map
      (homOfLE (show V ≤ U from inf_le_left)).op (p.val.ker.toModulesι.app U t)) = z := by
    have hrest := AffineSchemePoint.sectionEvaluation_mapOfLE (complexFibreMap C σ)
      (show V ≤ U from inf_le_left) Q (p.val.ker.toModulesι.app U t)
    have heq := congrArg (AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) QU)
      (hnt.trans hn0)
    have hrest0 := AffineSchemePoint.sectionEvaluation_mapOfLE (complexFibreMap C σ)
      (show U ≤ pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right) QU
      ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
        (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
        (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ))
    have hval : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) Q0
        ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
          (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
          (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) = z := by
      simpa only [sub_zero] using
        originalPointGlobalFrame_samePoint_evaluation C σ hSmooth p 0 z h0 hz b v τ hτ hι Q0 hQ0
    exact hrest.symm.trans (heq.trans (hrest0.symm.trans hval))
  exact hf

/-- The same original inclusion equations evaluate to `z-a` and `z`; hence
the actual original global divisor-line coordinate is `(z-a)/z`. -/
theorem originalPointDivisorTransitionValue_eq_ratio
    (a z : ℂ) (ha : a ∈ (d).chart.target) (hz : z ∈ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)))
    (hQ : Q.val ≫
      (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι =
      (originalChartPoint C σ hSmooth p z).val)
    (hz0 : z ≠ 0) :
    originalPointDivisorTransitionValue C σ hSmooth p a ha h0
      ((X).basicOpen v) τ hτ Q = (z - a) / z := by
  let W := (X).basicOpen v
  let U := pointIdealCommonFrameOpen C σ hSmooth p a W
  let V := U ⊓ originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  let s := originalPointCommonFrame C σ hSmooth p a ha W τ hτ
  let t := originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ
  let hs := originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ
  let ht := originalFixedCommonFrame_isFrame C σ hSmooth p a h0 W τ hτ
  let φ : Γ(complexFibre C σ, V) →+* ℂ :=
    (V.topIso.inv ≫ Q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have hm : φ ((complexFibre C σ).presheaf.map
      (homOfLE (show V ≤ U from inf_le_left)).op
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app U s)) = z - a :=
    originalPointCommonFrame_overlap_evaluation C σ hSmooth p a z ha hz b v τ hτ hι Q hQ
  have hf : φ ((complexFibre C σ).presheaf.map
      (homOfLE (show V ≤ U from inf_le_left)).op (p.val.ker.toModulesι.app U t)) = z :=
    originalFixedCommonFrame_overlap_evaluation C σ hSmooth p a z hz h0 b v τ hτ hι Q hQ
  change φ (originalPointDivisorInnerCoordinate C σ hSmooth p
    (originalChartPoint C σ hSmooth p a) s t hs ht) = (z - a) / z
  apply (eq_div_iff hz0).mpr
  have hr := congrArg φ
    (originalPointDivisorInnerCoordinate_mul_fixedEquation C σ hSmooth p
      (originalChartPoint C σ hSmooth p a) s t hs ht)
  simp only [map_mul] at hr
  change φ (originalPointDivisorInnerCoordinate C σ hSmooth p
      (originalChartPoint C σ hSmooth p a) s t hs ht) *
      φ ((complexFibre C σ).presheaf.map
        (homOfLE (show V ≤ U from inf_le_left)).op (p.val.ker.toModulesι.app U t)) =
    φ ((complexFibre C σ).presheaf.map
      (homOfLE (show V ≤ U from inf_le_left)).op
      ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app U s)) at hr
  simpa only [hf, hm] using hr

/-- One constructed original diagonal frame and one uniform disk produce
genuine overlap lifts whose original global divisor-line transition has the
normalized logarithm `divisorLogCocycle`. No frame, lift, or comparison is a
premise of this endpoint. -/
theorem exists_originalPointDivisor_logarithmicTransition :
    ∃ (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
      (τ : Γ(I, (X).basicOpen v))
      (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v)) (ε : ℝ),
      (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p b v ∧
      0 < ε ∧ (ball (0 : ℂ) ε ⊆ (d).chart.target) ∧
      ∃ h0 : 0 ∈ (d).chart.target,
        ∀ a z : ℂ, ‖a‖ < ε / 4 → ε / 2 < ‖z‖ → ‖z‖ < ε →
          ∃ ha : a ∈ (d).chart.target,
          ∃ Q : ComplexFibreAffinePoint C σ
            (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
              originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)),
            Q.val ≫
              (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
                originalPointDivisorOuterOpen C σ p
                  (originalChartPoint C σ hSmooth p a)).ι =
                (originalChartPoint C σ hSmooth p z).val ∧
            originalPointDivisorTransitionValue C σ hSmooth p a ha h0
              ((X).basicOpen v) τ hτ Q = (z - a) / z ∧
            Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a z) =
              originalPointDivisorTransitionValue C σ hSmooth p a ha h0
                ((X).basicOpen v) τ hτ Q := by
  letI : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
  obtain ⟨b, v, τ, hτ, hι, ε, hε, hdom, h0, hframes⟩ :=
    exists_originalGlobalPointIdeal_uniformFrames C σ hSmooth p
  have hsub : ball (0 : ℂ) ε ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from
      ⟨hz, mem_ball_self hε⟩)).1.1
  refine ⟨b, v, τ, hτ, ε, hι, hε, hsub, h0, ?_⟩
  intro a z haε hzlower hzupper
  have haBall : a ∈ ball (0 : ℂ) ε := by
    simp only [mem_ball, dist_zero_right]
    linarith
  have hzBall : z ∈ ball (0 : ℂ) ε := by
    simpa only [mem_ball, dist_zero_right] using hzupper
  obtain ⟨ha, hs, ht, hinner⟩ := hframes a haBall
  have hz : z ∈ (d).chart.target := hsub hzBall
  have hz0 : z ≠ 0 := by
    intro he
    simp only [he, norm_zero] at hzlower
    linarith
  have hzPhysical : originalChartPoint C σ hSmooth p z ∈
      movingDivisorOuterOpen C σ hSmooth p ε hε hsub := by
    rw [← chosenMovingDisk_point_eq_originalChartPoint C σ hSmooth p ε hε hsub z]
    change (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      (complexFibreCanonicalUnitFrameChart C σ p)).symm z ∈ _
    apply (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p ε hε hsub ?_).mpr hzlower
    rw [canonicalMovingChart_target]
    exact hz
  have hzOuter := movingDivisorOuterOpen_mem_originalPointDivisorOuterOpen
    C σ hSmooth p ε hε hsub haε hzPhysical
  let V := pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) ⊓
    originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)
  let Q : ComplexFibreAffinePoint C σ V := complexRationalPointLift C σ V
    (originalChartPoint C σ hSmooth p z) ⟨hinner z hzBall, hzOuter⟩
  have hQ : Q.val ≫ V.ι = (originalChartPoint C σ hSmooth p z).val :=
    congrArg Subtype.val (complexRationalPointLift_inclusion C σ V
      (originalChartPoint C σ hSmooth p z) ⟨hinner z hzBall, hzOuter⟩)
  have hr := originalPointDivisorTransitionValue_eq_ratio C σ hSmooth p
    a z ha hz h0 b v τ hτ hι Q hQ hz0
  exact ⟨ha, Q, hQ, hr,
    (divisorLogCocycle_exp C σ hSmooth p ε hε hsub haε hzlower.le).trans hr.symm⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
