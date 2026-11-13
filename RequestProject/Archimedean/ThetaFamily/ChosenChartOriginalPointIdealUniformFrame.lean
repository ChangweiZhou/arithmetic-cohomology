import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdealFrame

/-!
# Original point-ideal frames on one uniform coordinate disk

The frame, its original inclusion, and the single product disk are chosen
simultaneously from `tensorDiagonal_exists_moduleFrame`. Every point in the
disk lifts to the actual sliced frame open. Evaluation uses that lift's
original scheme map and the canonical `ΓSpecIso`, and gives exactly `z-a`.
No frame, coefficient comparison, or point-map identity is a final premise.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

/-- The one restricted/transported section origin used by the original fixed factor. -/
private def pointIdealRestrictedTransportedFrame {Z : Scheme.{0}}
    (F G : Z.Modules) (e : F ≅ G) (U V : Z.Opens) (h : V ≤ U)
    (s : Γ(F, U)) : Γ(G, V) :=
  e.hom.app V (F.presheaf.map (homOfLE h).op s)

/-- The existing transported section preserves an actual inclusion triangle.
The proof is carried out before specializing the scheme and module objects. -/
private theorem pointIdealRestrictedTransportedFrame_inclusion {Z : Scheme.{0}}
    (F G : Z.Modules) (e : F ≅ G) (U V : Z.Opens) (h : V ≤ U)
    (s : Γ(F, U))
    (jF : F ⟶ (SheafOfModules.unit Z.ringCatSheaf : Z.Modules))
    (jG : G ⟶ (SheafOfModules.unit Z.ringCatSheaf : Z.Modules))
    (he : e.hom ≫ jG = jF) :
    jG.app V (pointIdealRestrictedTransportedFrame (Z := Z) F G e U V h s) =
      jF.app V (F.presheaf.map (homOfLE h).op s) := by
  change (e.hom ≫ jG).app V (F.presheaf.map (homOfLE h).op s) = _
  exact congrArg
    (fun k : F ⟶ (SheafOfModules.unit Z.ringCatSheaf : Z.Modules) =>
      k.app V (F.presheaf.map (homOfLE h).op s)) he

private theorem pointIdealRestrictedTransportedFrame_isFrame {Z : Scheme.{0}}
    (F G : Z.Modules) (e : F ≅ G) (U V : Z.Opens) (h : V ≤ U)
    (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn (X := Z) (M := F) (U := U) s U) :
    Scheme.Modules.IsFrameOn (X := Z) (M := G) (U := V)
      (pointIdealRestrictedTransportedFrame F G e U V h s) V :=
  Scheme.Modules.IsFrameOn.map_iso (X := Z) (M := F) (N := G) (U := V) (V := V)
    (s := F.presheaf.map (homOfLE h).op s)
    ((hs.map (homOfLE h)).mono h) e

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "Y" => affineScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
attribute [local instance] sliceSectionAlgebra

/-- Equality transport of the actual point-ideal module preserves its
original inclusion as a morphism, without expanding a concrete section. -/
private theorem pointIdealEqToIso_inclusion
    (q₀ q₁ : ComplexRationalPoint C σ) (h : q₀ = q₁) :
    (show q₀.val.ker.toModules ≅ q₁.val.ker.toModules from
      eqToIso (congrArg
        (fun q : ComplexRationalPoint C σ =>
          Scheme.IdealSheafData.toModules (Scheme.Hom.ker q.val)) h)).hom ≫
        q₁.val.ker.toModulesι = q₀.val.ker.toModulesι := by
  cases h
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]

/-- The original affine evaluation is over its original complex structure. -/
theorem evaluationSpec_over (z : ℂ) :
    evaluationSpec C σ hSmooth p z ≫ affineStructure C σ hSmooth p = 𝟙 _ := by
  rw [evaluationSpec, affineStructure, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  exact (evaluation C σ hSmooth p z).commutes c

/-- The genuine chart point lifted to the actual sliced frame open. -/
def pointIdealFramePoint (a z : ℂ) (W : (X).Opens)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W) :
    AffineSchemePoint (affineStructure C σ hSmooth p)
      (pointIdealFrameOpen C σ hSmooth p a W) :=
  Classical.choose (exists_affineSchemePoint_of_mem (affineStructure C σ hSmooth p)
    (pointIdealFrameOpen C σ hSmooth p a W) (evaluationSpec C σ hSmooth p z)
    (evaluationSpec_over C σ hSmooth p z) hzW)

theorem pointIdealFramePoint_comp (a z : ℂ) (W : (X).Opens)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W) :
    (pointIdealFramePoint C σ hSmooth p a z W hzW).val ≫
        (pointIdealFrameOpen C σ hSmooth p a W).ι =
      evaluationSpec C σ hSmooth p z :=
  Classical.choose_spec (exists_affineSchemePoint_of_mem (affineStructure C σ hSmooth p)
    (pointIdealFrameOpen C σ hSmooth p a W) (evaluationSpec C σ hSmooth p z)
    (evaluationSpec_over C σ hSmooth p z) hzW)

/-- Evaluation of a section on the actual inner scheme by its actual point. -/
def pointIdealFrameEvaluation (a z : ℂ) (W : (X).Opens)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W)
    (s : Γ((pointIdealFrameOpen C σ hSmooth p a W).toScheme, ⊤)) : ℂ :=
  ((pointIdealFramePoint C σ hSmooth p a z W hzW).val.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s

/-- Actual section evaluation follows the literal slice/product scheme map. -/
theorem pointIdealFrameEvaluation_pullback (a z : ℂ) (W : (X).Opens)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W) (s : Γ(X, ⊤)) :
    pointIdealFrameEvaluation C σ hSmooth p a z W hzW
      ((pointIdealFrameMap C σ hSmooth p a W).appTop s) =
        evaluationGlobal C σ hSmooth p (z, a) s := by
  change ((pointIdealFrameMap C σ hSmooth p a W).appTop ≫
    (pointIdealFramePoint C σ hSmooth p a z W hzW).val.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s = _
  rw [← Scheme.Hom.comp_appTop_assoc, pointIdealFrameMap, ← Category.assoc,
    pointIdealFramePoint_comp, evaluationSpec_diagonalSliceSpec, productPoint,
    Scheme.ΓSpecIso_naturality]
  rfl

/-- Restricting the original global coordinate and then pulling it to the
inner scheme is its literal global pullback. -/
theorem pointIdealFrameMap_coordinate (a : ℂ)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b)) :
    (pointIdealFrameMap C σ hSmooth p a ((X).basicOpen v)).appLE ((X).basicOpen v) ⊤
        (pointIdealFrameMap_preimage C σ hSmooth p a ((X).basicOpen v)).ge
        (coordinateFrameSection C σ hSmooth p b v) =
      (pointIdealFrameMap C σ hSmooth p a ((X).basicOpen v)).appTop
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) := by
  let t := pointIdealFrameMap C σ hSmooth p a ((X).basicOpen v)
  have h : affineSectionRestriction
      (((X).basicOpen_le v).trans ((X).basicOpen_le b)) ≫
      t.appLE ((X).basicOpen v) ⊤
        (pointIdealFrameMap_preimage C σ hSmooth p a ((X).basicOpen v)).ge =
      t.appTop := by
    simpa only [affineSectionRestriction, Scheme.Hom.appLE_eq_app] using
      t.map_appLE (pointIdealFrameMap_preimage C σ hSmooth p a ((X).basicOpen v)).ge
        (homOfLE (((X).basicOpen_le v).trans ((X).basicOpen_le b))).op
  exact congrArg (fun f : Γ(X, ⊤) ⟶
      Γ((pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)).toScheme, ⊤) =>
        f.hom (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))) h

/-- Evaluation of the actual included slice frame is precisely `z-a`.
The coefficient premise here is discharged by the final existence theorem. -/
theorem pointIdealSliceFrame_evaluation (a z : ℂ)
    (ha : a ∈ (d).chart.target) (hz : z ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)) :
    pointIdealFrameEvaluation C σ hSmooth p a z ((X).basicOpen v) hzW
      ((pointIdealFrameInclusion C σ hSmooth p a ((X).basicOpen v)).app ⊤
        (pointIdealSliceFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)) = z - a := by
  rw [pointIdealSliceFrame_coordinate_inclusion C σ hSmooth p a ha b v τ hτ hι,
    pointIdealFrameMap_coordinate, pointIdealFrameEvaluation_pullback,
    evaluationGlobal_tensorGlobalSection]
  exact evaluationTensor_diagonalEquation C σ hSmooth p hz ha

/-- One constructed diagonal frame and one uniform disk give actual frames
of every original global point ideal on its sliced open. The original
inclusion evaluates exactly to `z-a`; no frame or scalar is supplied. -/
theorem exists_originalPointIdeal_uniformFrames :
    ∃ b : Γ(X, ⊤), ∃ v : Γ(X, (X).basicOpen b),
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen v ∧
      ∃ τ : Γ(I, (X).basicOpen v),
        ∃ hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v),
        (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
          coordinateFrameSection C σ hSmooth p b v ∧
        ∃ ε : ℝ, 0 < ε ∧
          ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε ⊆ principalDomain C σ hSmooth p b ∧
          (∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
            productPoint C σ hSmooth p w default ∈ (X).basicOpen v) ∧
          ∀ a ∈ ball (0 : ℂ) ε, ∃ ha : a ∈ (d).chart.target,
            Scheme.Modules.IsFrameOn
              («X» := (pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)).toScheme)
              (M := pointIdealFrameModule C σ hSmooth p a ((X).basicOpen v)) (U := ⊤)
              (pointIdealSliceFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ) ⊤ ∧
            (∀ z ∈ ball (0 : ℂ) ε,
              ∃ hzW : evaluationSpec C σ hSmooth p z default ∈
                pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v),
              pointIdealFrameEvaluation C σ hSmooth p a z ((X).basicOpen v) hzW
                ((pointIdealFrameInclusion C σ hSmooth p a ((X).basicOpen v)).app ⊤
                  (pointIdealSliceFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)) = z - a) := by
  obtain ⟨b, v, hc, τ, hτ, hι, ε, hε, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  refine ⟨b, v, hc, τ, hτ, hι, ε, hε, hdom, hmem, ?_⟩
  intro a ha
  have ha' : a ∈ (d).chart.target :=
    (hdom (show (a, a) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from ⟨ha, ha⟩)).1.2
  refine ⟨ha', pointIdealSliceFrame_isFrame C σ hSmooth p a ha'
    ((X).basicOpen v) τ hτ, ?_⟩
  intro z hz
  have hz' : z ∈ (d).chart.target := (hdom (show
    (z, a) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from ⟨hz, ha⟩)).1.1
  have hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v) :=
    (evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z a ((X).basicOpen v)).mpr
      (hmem (z, a) ⟨hz, ha⟩)
  exact ⟨hzW, pointIdealSliceFrame_evaluation C σ hSmooth p a z ha' hz' b v τ hτ hι hzW⟩


/-- Frame recovery through an open immersion, used below only for the actual
inner-open inclusion and the chosen affine `fromSpec`. The section itself
is unchanged; the coefficient ring is transported by the actual `appIso`. -/
private theorem frameOn_image_of_restrict {T Z : Scheme.{0}}
    (j : T ⟶ Z) [IsOpenImmersion j] (F : Z.Modules) (U : T.Opens)
    (s : Γ(F.restrict j, U)) (hs : Scheme.Modules.IsFrameOn s U) :
    Scheme.Modules.IsFrameOn (show Γ(F, j ''ᵁ U) from s) (j ''ᵁ U) := by
  have himage (V : T.Opens) (hV : V ≤ U) :
      Function.Bijective (fun c : Γ(Z, j ''ᵁ V) =>
        c • F.presheaf.map (homOfLE (j.image_mono hV)).op s) := by
    have hfun : (fun c : Γ(Z, j ''ᵁ V) =>
        c • F.presheaf.map (homOfLE (j.image_mono hV)).op s) =
      (fun c : Γ(T, V) =>
        c • (F.restrict j).presheaf.map (homOfLE hV).op s) ∘ (j.appIso V).hom := by
      funext c
      change c • F.presheaf.map (homOfLE (j.image_mono hV)).op s =
        (j.appIso V).inv ((j.appIso V).hom c) •
          F.presheaf.map (homOfLE (j.image_mono hV)).op s
      have hc : (j.appIso V).inv ((j.appIso V).hom c) = c :=
        congrArg (fun f : Γ(Z, j ''ᵁ V) ⟶ Γ(Z, j ''ᵁ V) => f.hom c)
          (j.appIso V).hom_inv_id
      rw [hc]
    rw [hfun]
    exact (hs hV hV).comp (ConcreteCategory.bijective_of_isIso (j.appIso V).hom)
  intro V hV _
  have hpre : j ⁻¹ᵁ V ≤ U := by
    simpa only [j.preimage_image_eq] using j.preimage_mono hV
  have hVrange : V ≤ j.opensRange := hV.trans (j.image_le_opensRange U)
  have he : j ''ᵁ j ⁻¹ᵁ V = V := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hVrange]
  obtain ⟨V', hV', rfl⟩ :
      ∃ V' : T.Opens, V' ≤ U ∧ j ''ᵁ V' = V := ⟨j ⁻¹ᵁ V, hpre, he⟩
  exact himage V' hV'

/-- The original complex-fibre image of the actual sliced frame open. -/
def pointIdealGlobalFrameOpen (a : ℂ) (W : (X).Opens) : (complexFibre C σ).Opens :=
  (d).isAffineOpen.fromSpec ''ᵁ
    ((pointIdealFrameOpen C σ hSmooth p a W).ι ''ᵁ ⊤)

theorem pointIdealGlobalFrameOpen_eq_image (a : ℂ) (W : (X).Opens) :
    pointIdealGlobalFrameOpen C σ hSmooth p a W =
      ((pointIdealFrameOpen C σ hSmooth p a W).ι ≫ (d).isAffineOpen.fromSpec) ''ᵁ ⊤ :=
  (Scheme.Hom.comp_image _ _ _).symm

/-- This is the same literal section as the restricted slice frame, now
viewed in the original global point ideal over its actual image open. -/
def originalPointGlobalFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ((originalChartPoint C σ hSmooth p a).val.ker.toModules,
      pointIdealGlobalFrameOpen C σ hSmooth p a W) :=
  pointIdealSliceFrame C σ hSmooth p a ha W τ hτ

theorem originalPointGlobalFrame_isFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn («X» := complexFibre C σ)
      (M := (originalChartPoint C σ hSmooth p a).val.ker.toModules) (U := pointIdealGlobalFrameOpen C σ hSmooth p a W)
      (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ)
      (pointIdealGlobalFrameOpen C σ hSmooth p a W) :=
  frameOn_image_of_restrict (d).isAffineOpen.fromSpec
    (originalChartPoint C σ hSmooth p a).val.ker.toModules _ _
    (frameOn_image_of_restrict (pointIdealFrameOpen C σ hSmooth p a W).ι
      (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
        (d).isAffineOpen.fromSpec) _ _
      (pointIdealSliceFrame_isFrame C σ hSmooth p a ha W τ hτ))

/-- Both original restriction ring isomorphisms carry the original global
inclusion to the already normalized inner inclusion, literally. -/
theorem originalPointGlobalFrame_inclusion (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    ((pointIdealFrameOpen C σ hSmooth p a W).ι.appIso ⊤).hom
      (((d).isAffineOpen.fromSpec.appIso
          ((pointIdealFrameOpen C σ hSmooth p a W).ι ''ᵁ ⊤)).hom
        ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
          (pointIdealGlobalFrameOpen C σ hSmooth p a W)
          (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ))) =
      (pointIdealFrameInclusion C σ hSmooth p a W).app ⊤
        (pointIdealSliceFrame C σ hSmooth p a ha W τ hτ) := rfl

/-- Evaluation of the original global inclusion, through the two original
open-immersion section isomorphisms and the actual lifted point, is `z-a`. -/
theorem originalPointGlobalFrame_evaluation (a z : ℂ)
    (ha : a ∈ (d).chart.target) (hz : z ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b)) (τ : Γ(I, (X).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)) :
    pointIdealFrameEvaluation C σ hSmooth p a z ((X).basicOpen v) hzW
      (((pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)).ι.appIso ⊤).hom
        (((d).isAffineOpen.fromSpec.appIso
          ((pointIdealFrameOpen C σ hSmooth p a ((X).basicOpen v)).ι ''ᵁ ⊤)).hom
          ((originalChartPoint C σ hSmooth p a).val.ker.toModulesι.app
            (pointIdealGlobalFrameOpen C σ hSmooth p a ((X).basicOpen v))
            (originalPointGlobalFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)))) = z - a := by
  rw [originalPointGlobalFrame_inclusion]
  exact pointIdealSliceFrame_evaluation C σ hSmooth p a z ha hz b v τ hτ hι hzW

/-- The original chart point lies in this original global image open. -/
theorem originalChartPoint_mem_globalFrameOpen (a z : ℂ) (W : (X).Opens)
    (hzW : evaluationSpec C σ hSmooth p z default ∈
      pointIdealFrameOpen C σ hSmooth p a W) :
    (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealGlobalFrameOpen C σ hSmooth p a W := by
  have he : evaluationSpec C σ hSmooth p z ≫ (d).isAffineOpen.fromSpec =
      (originalChartPoint C σ hSmooth p z).val :=
    (evaluationSpec_fromSpec C σ hSmooth p z).trans
      (originalChartPoint_val C σ hSmooth p z).symm
  have hm : (d).isAffineOpen.fromSpec (evaluationSpec C σ hSmooth p z default) ∈
      (d).isAffineOpen.fromSpec ''ᵁ pointIdealFrameOpen C σ hSmooth p a W :=
    ⟨evaluationSpec C σ hSmooth p z default, hzW, rfl⟩
  change (evaluationSpec C σ hSmooth p z ≫ (d).isAffineOpen.fromSpec) default ∈ _ at hm
  rw [he] at hm
  simpa only [pointIdealGlobalFrameOpen, Scheme.Opens.ι_image_top] using hm

/-- The common original-global inner open for the moving and fixed factors. -/
def pointIdealCommonFrameOpen (a : ℂ) (W : (X).Opens) : (complexFibre C σ).Opens :=
  pointIdealGlobalFrameOpen C σ hSmooth p a W ⊓
    pointIdealGlobalFrameOpen C σ hSmooth p 0 W

/-- Restriction of the moving frame on the original global ideal. -/
def originalPointCommonFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ((originalChartPoint C σ hSmooth p a).val.ker.toModules,
      pointIdealCommonFrameOpen C σ hSmooth p a W) :=
  (originalChartPoint C σ hSmooth p a).val.ker.toModules.presheaf.map
    (homOfLE inf_le_left).op (originalPointGlobalFrame C σ hSmooth p a ha W τ hτ)

/-- The fixed factor is the original point `p`, via the proved centered
chart identity, rather than an unidentified zero-parameter point. -/
def originalFixedCommonFrame (a : ℂ) (h0 : 0 ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(p.val.ker.toModules, pointIdealCommonFrameOpen C σ hSmooth p a W) :=
  pointIdealRestrictedTransportedFrame
    (Z := complexFibre C σ)
    (originalChartPoint C σ hSmooth p 0).val.ker.toModules p.val.ker.toModules
    (show (originalChartPoint C σ hSmooth p 0).val.ker.toModules ≅ p.val.ker.toModules from
      eqToIso (congrArg
        (fun q : ComplexRationalPoint C σ =>
          Scheme.IdealSheafData.toModules (Scheme.Hom.ker q.val))
        (originalChartPoint_zero C σ hSmooth p)))
    (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
    (pointIdealCommonFrameOpen C σ hSmooth p a W) inf_le_right
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)

/-- The actual original fixed-frame inclusion is the inclusion of the
restricted zero-parameter frame, via the same defining transport origin. -/
theorem originalFixedCommonFrame_inclusion (a : ℂ)
    (h0 : 0 ∈ (d).chart.target) (W : (X).Opens)
    (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    p.val.ker.toModulesι.app (pointIdealCommonFrameOpen C σ hSmooth p a W)
        (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ) =
      (originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
        (pointIdealCommonFrameOpen C σ hSmooth p a W)
        ((originalChartPoint C σ hSmooth p 0).val.ker.toModules.presheaf.map
          (homOfLE (show pointIdealCommonFrameOpen C σ hSmooth p a W ≤
              pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right)).op
          (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) :=
  pointIdealRestrictedTransportedFrame_inclusion
    (Z := complexFibre C σ)
    (originalChartPoint C σ hSmooth p 0).val.ker.toModules p.val.ker.toModules
    (show (originalChartPoint C σ hSmooth p 0).val.ker.toModules ≅ p.val.ker.toModules from
      eqToIso (congrArg
        (fun q : ComplexRationalPoint C σ =>
          Scheme.IdealSheafData.toModules (Scheme.Hom.ker q.val))
        (originalChartPoint_zero C σ hSmooth p)))
    (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
    (pointIdealCommonFrameOpen C σ hSmooth p a W) inf_le_right
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)
    (originalChartPoint C σ hSmooth p 0).val.ker.toModulesι
    p.val.ker.toModulesι
    (pointIdealEqToIso_inclusion C σ (originalChartPoint C σ hSmooth p 0) p
      (originalChartPoint_zero C σ hSmooth p))

theorem originalPointCommonFrame_isFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn («X» := complexFibre C σ)
      (M := (originalChartPoint C σ hSmooth p a).val.ker.toModules) (U := pointIdealCommonFrameOpen C σ hSmooth p a W)
      (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
      (pointIdealCommonFrameOpen C σ hSmooth p a W) :=
  ((originalPointGlobalFrame_isFrame C σ hSmooth p a ha W τ hτ).map
    (homOfLE inf_le_left)).mono inf_le_left

theorem originalFixedCommonFrame_isFrame (a : ℂ) (h0 : 0 ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn («X» := complexFibre C σ)
      (M := p.val.ker.toModules) (U := pointIdealCommonFrameOpen C σ hSmooth p a W)
      (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
      (pointIdealCommonFrameOpen C σ hSmooth p a W) :=
  pointIdealRestrictedTransportedFrame_isFrame
    (Z := complexFibre C σ)
    (originalChartPoint C σ hSmooth p 0).val.ker.toModules p.val.ker.toModules
    (show (originalChartPoint C σ hSmooth p 0).val.ker.toModules ≅ p.val.ker.toModules from
      eqToIso (congrArg
        (fun q : ComplexRationalPoint C σ =>
          Scheme.IdealSheafData.toModules (Scheme.Hom.ker q.val))
        (originalChartPoint_zero C σ hSmooth p)))
    (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
    (pointIdealCommonFrameOpen C σ hSmooth p a W) inf_le_right
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)
    (originalPointGlobalFrame_isFrame C σ hSmooth p 0 h0 W τ hτ)

/-- The single diagonal-frame choice supplies both original global ideal
frames on their actual common image open, uniformly for one coordinate disk.
This endpoint is ready for the existing original dual/tensor frame APIs. -/
theorem exists_originalGlobalPointIdeal_uniformFrames :
    ∃ b : Γ(X, ⊤), ∃ v : Γ(X, (X).basicOpen b), ∃ τ : Γ(I, (X).basicOpen v),
      ∃ hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v),
      (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p b v ∧
      ∃ ε : ℝ, 0 < ε ∧
        ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε ⊆ principalDomain C σ hSmooth p b ∧
        ∃ h0 : 0 ∈ (d).chart.target,
          ∀ a ∈ ball (0 : ℂ) ε, ∃ ha : a ∈ (d).chart.target,
            Scheme.Modules.IsFrameOn («X» := complexFibre C σ)
              (M := (originalChartPoint C σ hSmooth p a).val.ker.toModules)
              (U := pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v))
              (originalPointCommonFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ)
              (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v)) ∧
            Scheme.Modules.IsFrameOn («X» := complexFibre C σ)
              (M := p.val.ker.toModules)
              (U := pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v))
              (originalFixedCommonFrame C σ hSmooth p a h0 ((X).basicOpen v) τ hτ)
              (pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v)) ∧
            ∀ z ∈ ball (0 : ℂ) ε,
              (originalChartPoint C σ hSmooth p z).val default ∈
                pointIdealCommonFrameOpen C σ hSmooth p a ((X).basicOpen v) := by
  obtain ⟨b, v, hc, τ, hτ, hι, ε, hε, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self hε
  have h0 : (0 : ℂ) ∈ (d).chart.target :=
    (hdom (show (0, 0) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from ⟨h0ball, h0ball⟩)).1.1
  refine ⟨b, v, τ, hτ, hι, ε, hε, hdom, h0, ?_⟩
  intro a ha
  have ha' : a ∈ (d).chart.target :=
    (hdom (show (a, a) ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε from ⟨ha, ha⟩)).1.1
  refine ⟨ha', originalPointCommonFrame_isFrame C σ hSmooth p a ha' _ τ hτ,
    originalFixedCommonFrame_isFrame C σ hSmooth p a h0 _ τ hτ, ?_⟩
  intro z hz
  constructor
  · exact originalChartPoint_mem_globalFrameOpen C σ hSmooth p a z _
      ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z a _).mpr
        (hmem (z, a) ⟨hz, ha⟩))
  · exact originalChartPoint_mem_globalFrameOpen C σ hSmooth p 0 z _
      ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p z 0 _).mpr
        (hmem (z, 0) ⟨hz, h0ball⟩))

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
