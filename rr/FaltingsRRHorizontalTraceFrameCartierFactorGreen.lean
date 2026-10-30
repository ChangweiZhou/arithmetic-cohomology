import FaltingsRRActualGreenCotangentCoefficient
import FaltingsRRResidueCanonicalNorm
import RequestProject.Archimedean.ComplexFibrePrincipalGreenChange
import RequestProject.Archimedean.CartierPointKernelEvaluation

/-! Phase A3, (R3), analytic half: the original Green pole coefficient of a
section only depends on the section near the point, it changes by the point
value of a unit factor, and on a cotangent-frame chart it is the inverse norm
of the point value of the differential. The combination compares our frozen
Green coefficient `coef(t')` with Codex's weight `exp ρ / ‖δ‖` once the Cartier
section is written `s = λ · t'` near the support point. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierGreen
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance cartierGreenTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance cartierGreenAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (c : ComplexRationalPoint C σ)

/-- Evaluation of the canonical lift is compatible with restriction. -/
theorem lift_evaluation_restrict {W W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (hc : c.val default ∈ W) (hc' : c.val default ∈ W')
    (b : ComplexFibreOpenSectionRing C σ W) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ W' c hc') (affineSectionRestriction hWW b) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ W c hc) b := by
  rw [← AffineSchemePoint.sectionEvaluation_mapOfLE]
  congr 1
  symm
  apply complexRationalPointLift_eq
  rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE]
  exact complexRationalPointLift_inclusion C σ W' c hc'

/-- Principal-chart evaluation at the coordinate value `0` is evaluation at the
canonical lift of the chart centre. -/
theorem principalEvaluation_zero (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (hc : c.val default ∈ W) (b : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r 0 b =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ W c hc) b := by
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth c
  have hz := complexFibrePrincipalChart_green_pole_mem_target C σ hSmooth c W i a hW r hc
  have h := complexFibrePrincipalChartEvaluationAlgHom_green_pole C σ hSmooth c W i a hW r hz hc b
  change complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r
    (complexFibreCutoffLogChartPole C σ hSmooth c) b = _ at h
  rw [hξ] at h
  exact h

theorem principalChart_zero_mem (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (hc : c.val default ∈ W) :
    (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth c W i a hW r).target := by
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth c
  have hz := complexFibrePrincipalChart_green_pole_mem_target C σ hSmooth c W i a hW r hc
  change complexFibreCutoffLogChartPole C σ hSmooth c ∈ _ at hz
  rwa [hξ] at hz

/-- The Green pole coefficient at `0` is the regular-part exponential over the
norm of the chart derivative at `0`. -/
theorem coefficient_zero (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (b : ComplexFibreOpenSectionRing C σ W) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r b 0 =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected c).val c).re) /
        ‖deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r z b) 0‖ := by
  have h := complexFibreCartierGreenNormCoefficient_pole C σ hSmooth P A hConnected c W i a hW r b
  rw [complexFibreCartierGreen_chartPole_eq_zero] at h
  exact h

/-- **Locality**: the Green pole coefficient is unchanged on a smaller principal chart. -/
theorem coefficient_restrict {W W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (i' : W' ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a' : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW' : W' = (complexFibre C σ).basicOpen a') (r' : ComplexFibreAffinePoint C σ W')
    (hc' : c.val default ∈ W') (b : ComplexFibreOpenSectionRing C σ W) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W' i' a' hW' r'
        (affineSectionRestriction hWW b) 0 =
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r b 0 := by
  rw [coefficient_zero, coefficient_zero]
  have hz' := principalChart_zero_mem C σ hSmooth c W' i' a' hW' r' hc'
  have hd : deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W' i' a' hW' r' z
        (affineSectionRestriction hWW b)) 0 =
      deriv (fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r z b) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(complexFibrePrincipalChart C σ hSmooth c W' i' a' hW' r').open_target.mem_nhds hz']
      with w hw
    exact ResidueCanonicalNorm.principalChartEvaluation_restrict C σ hSmooth c hWW i a hW r i' a' hW' r' hw b
  rw [hd]

/-- **Unit change**: `coef(u · t) = coef(t) / ‖u(c)‖` when `t(c) = 0`. -/
theorem coefficient_mul (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (hc : c.val default ∈ W) (t₁ t₂ u : ComplexFibreOpenSectionRing C σ W)
    (hu : t₂ = u * t₁)
    (ht : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ W c hc) t₁ = 0) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r t₂ 0 =
      complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r t₁ 0 /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ W c hc) u‖ := by
  have hξ := complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth c
  have hz := principalChart_zero_mem C σ hSmooth c W i a hW r hc
  have h := complexFibrePrincipalGreenNormCoefficient_change C σ hSmooth c W i a hW r
    (complexFibreCartierGreenRegularPartInChart C σ hSmooth P A hConnected c) 0 hz t₁ t₂ u hu
    (by rw [principalEvaluation_zero C σ hSmooth c W i a hW r hc]; exact ht) 0
  rw [principalEvaluation_zero C σ hSmooth c W i a hW r hc] at h
  unfold complexFibreCartierGreenNormCoefficient
  rw [hξ]
  exact h

/-- **Cotangent restriction**: the cotangent-frame coordinate of `d b` restricts
to the coordinate of `d (b|W')`. -/
theorem cotangent_restrict {W W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (hWc : W ≤ cotangentFrameDom C σ hSmooth c) (hWa : IsAffineOpen W) (hWa' : IsAffineOpen W')
    (b : ComplexFibreOpenSectionRing C σ W) :
    (cotangentFrame C σ hSmooth c).e W' (hWW.trans hWc)
        (coordinateDifferentialSectionsEquiv C σ W' hWa'
          (KaehlerDifferential.D ℂ _ (affineSectionRestriction hWW b))) =
      affineSectionRestriction hWW ((cotangentFrame C σ hSmooth c).e W hWc
        (coordinateDifferentialSectionsEquiv C σ W hWa (KaehlerDifferential.D ℂ _ b))) := by
  have hres := (cotangentFrame C σ hSmooth c).res W W' hWc hWW
    (coordinateDifferentialSectionsEquiv C σ W hWa (KaehlerDifferential.D ℂ _ b))
  refine Eq.trans ?_ hres
  congr 1
  letI : Algebra (ComplexFibreOpenSectionRing C σ W) (ComplexFibreOpenSectionRing C σ W') :=
    (affineSectionRestriction hWW).hom.toAlgebra
  letI : IsScalarTower ℂ (ComplexFibreOpenSectionRing C σ W)
      (ComplexFibreOpenSectionRing C σ W') :=
    IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t) (affineSectionScalarMap_restrict (complexFibreMap C σ) hWW)).symm
  refine Eq.symm ((AnthropicKaehlerSmoothBasis.res_toSh (complexFibreMap C σ) hWW
    (show (complexFibreMap C σ).kaehlerPresheaf.obj (Opposite.op W) from
      KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) b)).trans ?_)
  change (complexFibreMap C σ).kaehlerToSections W'
    (KaehlerDifferential.map ℂ ℂ (ComplexFibreOpenSectionRing C σ W)
      (ComplexFibreOpenSectionRing C σ W')
      (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) b)) = _
  rw [KaehlerDifferential.map_D]
  rfl

/-- **Cotangent formula** on a principal chart inside the cotangent-frame domain,
with the differential read on any bigger affine open `U` of that domain. -/
theorem coefficient_cotangent {U W : (complexFibre C σ).Opens} (hWU : W ≤ U)
    (hUc : U ≤ cotangentFrameDom C σ hSmooth c) (hUa : IsAffineOpen U)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW : W = (complexFibre C σ).basicOpen a) (r : ComplexFibreAffinePoint C σ W)
    (hc : c.val default ∈ W) (hcU : c.val default ∈ U)
    (s : ComplexFibreOpenSectionRing C σ U) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W i a hW r
        (affineSectionRestriction hWU s) 0 =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected c).val c).re) /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ U c hcU)
          ((cotangentFrame C σ hSmooth c).e U hUc
            (coordinateDifferentialSectionsEquiv C σ U hUa (KaehlerDifferential.D ℂ _ s)))‖ := by
  have hWa : IsAffineOpen W := by
    rw [hW]; exact (complexFibreChosenChart C σ hSmooth c).isAffineOpen.basicOpen a
  have hz := principalChart_zero_mem C σ hSmooth c W i a hW r hc
  have h := actualOriginalGreenCoefficient_cotangent C σ hSmooth P A hConnected c W i a hW r
    (hWU.trans hUc) hz (affineSectionRestriction hWU s)
  rw [h, principalEvaluation_zero C σ hSmooth c W i a hW r hc,
    cotangent_restrict C σ hSmooth c hWU hUc hUa hWa s,
    lift_evaluation_restrict C σ c hWU hcU hc]

/-- **Analytic R3 comparison.** Let `t'` be a section vanishing at `c` on a
principal chart `W'`, and `s` a section on an affine open `U` of the
cotangent-frame domain, with `s = λ · t'` on an open `W₁ ≤ W' ⊓ U` around `c`.
Then `coef_{W'}(t') / ‖λ(c)‖ = exp(-Re ρ(c)) / ‖(d s)(c)‖`. -/
theorem coefficient_div_eq_cotangent {U W' W₁ : (complexFibre C σ).Opens}
    (hUc : U ≤ cotangentFrameDom C σ hSmooth c) (hUa : IsAffineOpen U)
    (i' : W' ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
    (a' : ComplexFibreChartSectionRing C σ hSmooth c)
    (hW' : W' = (complexFibre C σ).basicOpen a') (r' : ComplexFibreAffinePoint C σ W')
    (h₁' : W₁ ≤ W') (h₁U : W₁ ≤ U) (hc₁ : c.val default ∈ W₁)
    (t' : ComplexFibreOpenSectionRing C σ W') (s : ComplexFibreOpenSectionRing C σ U)
    (l : ComplexFibreOpenSectionRing C σ W₁)
    (hs : affineSectionRestriction h₁U s = l * affineSectionRestriction h₁' t')
    (ht' : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ W' c (h₁' hc₁)) t' = 0) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c W' i' a' hW' r' t' 0 /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ W₁ c hc₁) l‖ =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected c).val c).re) /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ U c (h₁U hc₁))
          ((cotangentFrame C σ hSmooth c).e U hUc
            (coordinateDifferentialSectionsEquiv C σ U hUa (KaehlerDifferential.D ℂ _ s)))‖ := by
  -- a principal chart `W₀ ≤ W₁ ⊓ U ⊓ cotangentFrameDom` around `c`
  obtain ⟨a₀, ha₀, hc₀⟩ := (complexFibreChosenChart C σ hSmooth c).isAffineOpen.exists_basicOpen_le
    (V := W₁) ⟨c.val default, hc₁⟩ (i' (h₁' hc₁))
  let W₀ := (complexFibre C σ).basicOpen a₀
  have h₀₁ : W₀ ≤ W₁ := ha₀
  have i₀ : W₀ ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen :=
    (complexFibre C σ).basicOpen_le a₀
  let r₀ := complexRationalPointLift C σ W₀ c hc₀
  have hres : ∀ {X Y Z : (complexFibre C σ).Opens} (h₁ : Y ≤ X) (h₂ : Z ≤ Y)
      (b : ComplexFibreOpenSectionRing C σ X),
      affineSectionRestriction h₂ (affineSectionRestriction h₁ b) =
        affineSectionRestriction (h₂.trans h₁) b := by
    intro X Y Z h₁ h₂ b
    change ((complexFibre C σ).presheaf.map (homOfLE h₁).op ≫
      (complexFibre C σ).presheaf.map (homOfLE h₂).op) b = _
    rw [← Functor.map_comp]
    rfl
  have hmul : affineSectionRestriction (h₀₁.trans h₁U) s =
      affineSectionRestriction h₀₁ l * affineSectionRestriction (h₀₁.trans h₁') t' := by
    rw [← hres h₁U h₀₁, hs, map_mul, hres]
  have ht₀ : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
      (complexRationalPointLift C σ W₀ c hc₀) (affineSectionRestriction (h₀₁.trans h₁') t') = 0 := by
    rw [lift_evaluation_restrict C σ c (h₀₁.trans h₁') (h₁' hc₁) hc₀]
    exact ht'
  have hcU := h₁U hc₁
  rw [← coefficient_restrict C σ hSmooth P A hConnected c (h₀₁.trans h₁') i' a' hW' r' i₀ a₀ rfl r₀ hc₀ t',
    ← lift_evaluation_restrict C σ c h₀₁ hc₁ hc₀ l,
    ← coefficient_mul C σ hSmooth P A hConnected c W₀ i₀ a₀ rfl r₀ hc₀ _ _ _ hmul ht₀]
  exact coefficient_cotangent C σ hSmooth P A hConnected c (h₀₁.trans h₁U) hUc hUa i₀ a₀ rfl r₀
    hc₀ hcU s

/-- The same comparison when the chart data of `t'` are indexed by a point `c'`
equal to `c`, and `t'` is a regular equation of the point ideal of `c'`. -/
theorem coefficient_div_eq_cotangent_of_eq (c' : ComplexRationalPoint C σ) (hcc : c' = c)
    {U W' W₁ : (complexFibre C σ).Opens}
    (hUc : U ≤ cotangentFrameDom C σ hSmooth c) (hUa : IsAffineOpen U)
    (i' : W' ≤ (complexFibreChosenChart C σ hSmooth c').affineOpen)
    (a' : ComplexFibreChartSectionRing C σ hSmooth c')
    (hW' : W' = (complexFibre C σ).basicOpen a') (r' : ComplexFibreAffinePoint C σ W')
    (hW'a : IsAffineOpen W')
    (h₁' : W₁ ≤ W') (h₁U : W₁ ≤ U) (hc₁ : c.val default ∈ W₁)
    (t' : ComplexFibreOpenSectionRing C σ W') (s : ComplexFibreOpenSectionRing C σ U)
    (l : ComplexFibreOpenSectionRing C σ W₁)
    (hs : affineSectionRestriction h₁U s = l * affineSectionRestriction h₁' t')
    (hI : c'.val.ker.ideal ⟨W', hW'a⟩ = Ideal.span {t'}) :
    complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected c' W' i' a' hW' r' t' 0 /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ W₁ c hc₁) l‖ =
      Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected c).val c).re) /
        ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexRationalPointLift C σ U c (h₁U hc₁))
          ((cotangentFrame C σ hSmooth c).e U hUc
            (coordinateDifferentialSectionsEquiv C σ U hUa (KaehlerDifferential.D ℂ _ s)))‖ := by
  subst hcc
  refine coefficient_div_eq_cotangent C σ hSmooth P A hConnected c' hUc hUa i' a' hW' r'
    h₁' h₁U hc₁ t' s l hs ?_
  let q := complexRationalPointLift C σ W' c' (h₁' hc₁)
  have hq : q.val ≫ W'.ι = c'.val :=
    congrArg Subtype.val (complexRationalPointLift_inclusion C σ W' c' (h₁' hc₁))
  apply sectionEvaluation_point_equation_zero (complexFibreMap C σ) ⟨W', hW'a⟩ q t'
  change (q.val ≫ W'.ι).ker.ideal ⟨W', hW'a⟩ = _
  rw [hq, hI]

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierGreen
