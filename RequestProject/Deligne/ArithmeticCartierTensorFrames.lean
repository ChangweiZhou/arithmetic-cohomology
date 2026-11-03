import RequestProject.Deligne.ArithmeticCartierTensorComparison

/-! The intrinsic Cartier comparison in the SAME actual common frames.
The required square is proved from original chart generators and actual
pullback units, rather than supplied as compatibility of two presentations. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
attribute [local irreducible] sheafTensor arithmeticCartierTensorComparison

private theorem pullbackSection_map {P X : Scheme.{0}} (u : P ⟶ X)
    {F G : X.Modules} (f : F ⟶ G) (W : X.Opens) (s : Γ(F, W)) :
    ((Scheme.Modules.pullback u).map f).app (u ⁻¹ᵁ W) (serrePullbackSection u F W s) =
      serrePullbackSection u G W (f.app W s) := by
  have h := congrArg (fun k => k.app W s)
    ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.naturality f)
  exact h.symm

private theorem pullbackChart_generator {P X : Scheme.{0}} (u : P ⟶ X)
    {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U) (hU : (⨆ i, U i) = ⊤) (i : ι) :
    (pullbackChartIso u g hU).hom.app (u ⁻¹ᵁ U i)
      (serrePullbackSection u (chartModule U g) (U i) (chartUnitFrame g i)) =
      chartUnitFrame (pullbackCocycle u g) i := by
  have h := congrArg (fun k => k.app (U i) (chartUnitFrame g i))
    (unit_comp_pullbackChartHom u g hU)
  change (pullbackChartHom u g hU).app (u ⁻¹ᵁ U i)
    (serrePullbackSection u (chartModule U g) (U i) (chartUnitFrame g i)) =
      (pullbackChartAdj u g hU).app (U i) (chartUnitFrame g i) at h
  rw [pullbackChartAdj, chartMap_app_chartUnitFrame] at h
  exact h

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  {L M : C.X.Modules}

/-- Actual left original line chart pulled to E. -/
def arithmeticCartierLeftFrameIso (a : AffineCommonFrames L M) :
    (Scheme.Modules.pullback E.ι).obj L ≅
      chartModule (fun i => E.ι ⁻¹ᵁ a.U i) (pullbackCocycle E.ι (lineFrameCocycle a.U a.A)) :=
  (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.A a.cover).symm ≪≫
    pullbackChartIso E.ι (lineFrameCocycle a.U a.A) a.cover

/-- Actual right original line chart pulled to E. -/
def arithmeticCartierRightFrameIso (a : AffineCommonFrames L M) :
    (Scheme.Modules.pullback E.ι).obj M ≅
      chartModule (fun i => E.ι ⁻¹ᵁ a.U i) (pullbackCocycle E.ι (lineFrameCocycle a.U a.B)) :=
  (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.B a.cover).symm ≪≫
    pullbackChartIso E.ι (lineFrameCocycle a.U a.B) a.cover

/-- The original tensor line's actual pulled chart; this is the target used
in the original finite-divisor section tensor constructor. -/
def arithmeticCartierProductFrameIso (a : AffineCommonFrames L M) :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅
      chartModule (fun i => E.ι ⁻¹ᵁ a.U i)
        (pullbackCocycle E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
          (lineFrameCocycle a.U a.B))) :=
  (Scheme.Modules.pullback E.ι).mapIso (tensorLineFrameIso a.U a.A a.B a.cover) ≪≫
    pullbackChartIso E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.B)) a.cover

/-- The tensor of the two actual pulled lines in that SAME product cocycle. -/
def arithmeticCartierTensorFrameIso (a : AffineCommonFrames L M) :
    sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M) ≅
      chartModule (fun i => E.ι ⁻¹ᵁ a.U i)
        (pullbackCocycle E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
          (lineFrameCocycle a.U a.B))) :=
  sheafTensorIso (arithmeticCartierLeftFrameIso C E a) (arithmeticCartierRightFrameIso C E a) ≪≫
    chartTensorIso (pullbackCocycle_product_transition E.ι (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.B)) (preimage_iSup_eq_top E.ι a.cover)

private theorem lineFrame_inv_generator {F : C.X.Modules} {ι : Type} (U : ι → C.X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i)) (hU : (⨆ i, U i) = ⊤) (i : ι) :
    (lineFrameIso U A hU).inv.app (U i) (((A i).e (U i) le_rfl).symm 1) =
      chartUnitFrame (lineFrameCocycle U A) i := by
  apply (chartSections (lineFrameCocycle U A) i le_rfl).injective
  rw [lineFrameIso_inv_coordinates]
  simp only [LinearEquiv.apply_symm_apply, chartUnitFrame]

private theorem tensorFrame_generator (a : AffineCommonFrames L M) (i : a.ι) :
    (tensorLineFrameIso a.U a.A a.B a.cover).hom.app (a.U i)
      (sheafTensorSection L M (a.U i)
        (((a.A i).e (a.U i) le_rfl).symm 1 ⊗ₜ[Γ(C.X, a.U i)]
          ((a.B i).e (a.U i) le_rfl).symm 1)) =
      chartUnitFrame (productChartCocycle (lineFrameCocycle a.U a.A) (lineFrameCocycle a.U a.B)) i := by
  apply (chartSections (productChartCocycle (lineFrameCocycle a.U a.A)
    (lineFrameCocycle a.U a.B)) i le_rfl).injective
  change tensorLineCoordinate a.U a.A a.B a.cover i (a.U i) le_rfl _ = _
  rw [tensorLineCoordinate_tmul]
  simp only [LinearEquiv.apply_symm_apply, one_mul, chartUnitFrame]

private theorem pulledFrame_generator {F : C.X.Modules} {ι : Type} (U : ι → C.X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i)) (hU : (⨆ i, U i) = ⊤) (i : ι) :
    (((Scheme.Modules.pullback E.ι).mapIso (lineFrameIso U A hU).symm) ≪≫
      pullbackChartIso E.ι (lineFrameCocycle U A) hU).hom.app (E.ι ⁻¹ᵁ U i)
      (serrePullbackSection E.ι F (U i) (((A i).e (U i) le_rfl).symm 1)) =
      chartUnitFrame (pullbackCocycle E.ι (lineFrameCocycle U A)) i := by
  change (pullbackChartIso E.ι (lineFrameCocycle U A) hU).hom.app (E.ι ⁻¹ᵁ U i)
    (((Scheme.Modules.pullback E.ι).map (lineFrameIso U A hU).inv).app (E.ι ⁻¹ᵁ U i)
      (serrePullbackSection E.ι F (U i) (((A i).e (U i) le_rfl).symm 1))) = _
  rw [pullbackSection_map, lineFrame_inv_generator C U A hU i]
  exact pullbackChart_generator E.ι (lineFrameCocycle U A) hU i

private theorem productFrame_generator (a : AffineCommonFrames L M) (i : a.ι) :
    (arithmeticCartierProductFrameIso C E a).hom.app (E.ι ⁻¹ᵁ a.U i)
      (serrePullbackSection E.ι (sheafTensor L M) (a.U i)
        (sheafTensorSection L M (a.U i)
          (((a.A i).e (a.U i) le_rfl).symm 1 ⊗ₜ[Γ(C.X, a.U i)]
            ((a.B i).e (a.U i) le_rfl).symm 1))) =
      chartUnitFrame (pullbackCocycle E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.B))) i := by
  change (pullbackChartIso E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.B)) a.cover).hom.app (E.ι ⁻¹ᵁ a.U i)
    (((Scheme.Modules.pullback E.ι).map (tensorLineFrameIso a.U a.A a.B a.cover).hom).app
      (E.ι ⁻¹ᵁ a.U i) (serrePullbackSection E.ι (sheafTensor L M) (a.U i) _)) = _
  rw [pullbackSection_map, tensorFrame_generator C a i]
  exact pullbackChart_generator E.ι _ a.cover i

private theorem tensorChart_generator {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    {gL gM gT : ChartCocycle U}
    (hg : ∀ i j, gT.transition i j = gL.transition i j * gM.transition i j)
    (hU : (⨆ i, U i) = ⊤) (i : ι) :
    (chartTensorIso hg hU).hom.app (U i)
      (sheafTensorSection (chartModule U gL) (chartModule U gM) (U i)
        (chartUnitFrame gL i ⊗ₜ[Γ(X, U i)] chartUnitFrame gM i)) = chartUnitFrame gT i := by
  rw [chartTensorIso_section]
  apply (chartSections gT i le_rfl).injective
  have hmul : chartSections gT i le_rfl (chartSecMul hg (chartUnitFrame gL i) (chartUnitFrame gM i)) =
      chartSections gL i le_rfl (chartUnitFrame gL i) *
        chartSections gM i le_rfl (chartUnitFrame gM i) := by
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
  rw [hmul]
  simp only [chartUnitFrame, LinearEquiv.apply_symm_apply, one_mul]

private theorem targetFrame_generator (a : AffineCommonFrames L M) (i : a.ι) :
    (arithmeticCartierTensorFrameIso C E a).hom.app (E.ι ⁻¹ᵁ a.U i)
      (sheafTensorSection ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M)
        (E.ι ⁻¹ᵁ a.U i)
        (serrePullbackSection E.ι L (a.U i) (((a.A i).e (a.U i) le_rfl).symm 1) ⊗ₜ[Γ(E.D, E.ι ⁻¹ᵁ a.U i)]
          serrePullbackSection E.ι M (a.U i) (((a.B i).e (a.U i) le_rfl).symm 1))) =
      chartUnitFrame (pullbackCocycle E.ι (productChartCocycle (lineFrameCocycle a.U a.A)
        (lineFrameCocycle a.U a.B))) i := by
  change (chartTensorIso (pullbackCocycle_product_transition E.ι (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.B)) (preimage_iSup_eq_top E.ι a.cover)).hom.app (E.ι ⁻¹ᵁ a.U i)
    ((sheafTensorMap (arithmeticCartierLeftFrameIso C E a).hom
      (arithmeticCartierRightFrameIso C E a).hom).app (E.ι ⁻¹ᵁ a.U i) _) = _
  rw [sheafTensorSection_map]
  change (chartTensorIso _ _).hom.app _
    (sheafTensorSection _ _ _
      ((((Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.A a.cover).symm) ≪≫
        pullbackChartIso E.ι (lineFrameCocycle a.U a.A) a.cover).hom.app _ _ ⊗ₜ[Γ(E.D, E.ι ⁻¹ᵁ a.U i)]
       (((Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.B a.cover).symm) ≪≫
        pullbackChartIso E.ι (lineFrameCocycle a.U a.B) a.cover).hom.app _ _)) = _
  rw [pulledFrame_generator C E a.U a.A a.cover i, pulledFrame_generator C E a.U a.B a.cover i]
  exact tensorChart_generator _ _ i

/-- The intrinsic comparison has EXACTLY the same original product-frame
coordinates. Compatibility is proved from actual units and chart generators. -/
theorem arithmeticCartierTensorComparison_frame_square (a : AffineCommonFrames L M) :
    arithmeticCartierTensorComparison C E L M ≫ (arithmeticCartierTensorFrameIso C E a).hom =
      (arithmeticCartierProductFrameIso C E a).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  apply (cancel_epi (tensorLineFrameIso a.U a.A a.B a.cover).inv).1
  apply chartModule_hom_ext _ a.cover
  intro i
  let e := tensorLineFrameIso a.U a.A a.B a.cover
  let γ := chartUnitFrame (productChartCocycle (lineFrameCocycle a.U a.A) (lineFrameCocycle a.U a.B)) i
  let β := sheafTensorSection L M (a.U i)
    (((a.A i).e (a.U i) le_rfl).symm 1 ⊗ₜ[Γ(C.X, a.U i)] ((a.B i).e (a.U i) le_rfl).symm 1)
  have hβ : e.inv.app (a.U i) γ = β := by
    change (appLinearEquiv e (a.U i)).symm γ = β
    exact (LinearEquiv.symm_apply_eq _).2 (tensorFrame_generator C a i).symm
  change (arithmeticCartierTensorFrameIso C E a).hom.app (E.ι ⁻¹ᵁ a.U i)
    ((arithmeticCartierTensorComparison C E L M).app (E.ι ⁻¹ᵁ a.U i)
      (serrePullbackSection E.ι (sheafTensor L M) (a.U i) (e.inv.app (a.U i) γ))) =
    (arithmeticCartierProductFrameIso C E a).hom.app (E.ι ⁻¹ᵁ a.U i)
      (serrePullbackSection E.ι (sheafTensor L M) (a.U i) (e.inv.app (a.U i) γ))
  rw [hβ, arithmeticCartierTensorComparison_section]
  exact (targetFrame_generator C E a i).trans (productFrame_generator C E a i).symm

/-- The SAME actual tensor comparison written in an original common frame. -/
def arithmeticCartierTensorIsoOn (a : AffineCommonFrames L M) :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅
      sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M) :=
  arithmeticCartierProductFrameIso C E a ≪≫ (arithmeticCartierTensorFrameIso C E a).symm

/-- Its entire sheaf map is the intrinsic comparison, not merely a scalar
or Picard-class representative of it. -/
theorem arithmeticCartierTensorIsoOn_hom (a : AffineCommonFrames L M) :
    (arithmeticCartierTensorIsoOn C E a).hom = arithmeticCartierTensorComparison C E L M := by
  symm
  apply (cancel_mono (arithmeticCartierTensorFrameIso C E a).hom).1
  simpa only [arithmeticCartierTensorIsoOn, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using arithmeticCartierTensorComparison_frame_square C E a

/-- Independence of the WHOLE sheaf comparison isomorphism from the original
common frame. Independence of the global-section tensor constructor is a
separate receiver triangle, proved after this sheaf comparison. -/
theorem arithmeticCartierTensorIsoOn_independent (a b : AffineCommonFrames L M) :
    arithmeticCartierTensorIsoOn C E a = arithmeticCartierTensorIsoOn C E b := by
  apply Iso.ext
  exact (arithmeticCartierTensorIsoOn_hom C E a).trans (arithmeticCartierTensorIsoOn_hom C E b).symm

/-- Genuine original rank-one coefficients make the intrinsic comparison
an isomorphism. No inverse, square or scalar normalization is an input. -/
theorem arithmeticCartierTensorComparison_isIso (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    IsIso (arithmeticCartierTensorComparison C E L M) := by
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
  let a := affineCommonFrames L M hL hM
  have hs := arithmeticCartierTensorComparison_frame_square C E a
  have he : arithmeticCartierTensorComparison C E L M =
      (arithmeticCartierProductFrameIso C E a ≪≫ (arithmeticCartierTensorFrameIso C E a).symm).hom := by
    apply (cancel_mono (arithmeticCartierTensorFrameIso C E a).hom).1
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hs
  rw [he]
  infer_instance

/-- Actual original Cartier tensor-pullback isomorphism, constructed from
its intrinsic map and the proved comparison square. -/
def arithmeticCartierTensorIso (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅
      sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M) := by
  haveI := arithmeticCartierTensorComparison_isIso C E hL hM
  exact asIso (arithmeticCartierTensorComparison C E L M)

theorem arithmeticCartierTensorIso_hom (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    (arithmeticCartierTensorIso C E hL hM).hom = arithmeticCartierTensorComparison C E L M := rfl

end ArithCoh.Deligne
