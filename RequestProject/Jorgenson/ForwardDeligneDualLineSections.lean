module

public import RequestProject.Jorgenson.ForwardDeligneDualLineDerivative
public import RequestProject.Archimedean.ComplexFibreComplementaryHolomorphicSections
public import RequestProject.Archimedean.ComplexFibreLineDbarKernel
public import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric
public import RequestProject.Archimedean.ComplexFibreWirtingerCovariance

/-!
# Item (3) of `ForwardDeligneDualAssembly`: complementary sections are sections of `L'`

Given a `DerivativeFrameAtlas` for `omegaAdj C` (the chart-level adjunction comparison on
X_σ, see `ForwardDeligneDualLineDerivative`/`ForwardDeligneDualLineKaehler`), the actual
complementary holomorphic sections of `L` (`ComplexFibreComplementaryHolomorphicSections`,
holomorphic coefficients over *all* frame-chart indices of `L` with the law
`t_i = g_ij⁻¹ t_j(T) T'`) are identified, complex-linearly, with the holomorphic sections of
`L' = arithmeticSerreTarget C L hL` in the branch's sense
(`complexFibreHolomorphicLineZeroSubmodule`, coefficients over *all* frame-chart indices of
`L'` with the law `f_i = g'_ij f_j`), hence with `ComplexFibreIntegratedH0 … L' P A H`.

The comparison of arbitrary chart frames uses, at each genuine point `p`, the gauge-fixed
`derivSerreIndex` centered at `p` built from chosen arithmetic frames (`auxSerre p`) and its
`L`-companion (`auxBase p`):

* forward: `f_i(z) = g'(i, auxSerre p)(p) · t_{auxBase p}(0)`, `p = φ_i⁻¹ z`;
* backward: `t_b(w) = g(b, auxBase p)(p)⁻¹ · f_{auxSerre p}(0) · (φ_b⁻¹ ≫ φ_p)'(w)`.

Independence of the auxiliary choices is exactly `complexLineTransitionAt_derivSerreFrame`
together with the complementary law and the chain rule for chart transitions; holomorphy
follows by fixing the auxiliary point locally.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
open scoped Topology ContDiff

namespace ArithCoh.Jorgenson.DeligneDualLine

section Charts

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance dualSectionsChartTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local notation "φ" => complexFibreGlobalChartAt C σ hSmooth

/-- Chain rule for the global chart transitions. -/
theorem globalTransition_deriv_comp (a b c : ComplexRationalPoint C σ) (w : ℂ)
    (hw : w ∈ ((φ a).symm.trans (φ b)).source) (hc : (φ a).symm w ∈ (φ c).source) :
    deriv ((φ a).symm.trans (φ c)) w =
      deriv ((φ b).symm.trans (φ c)) (((φ a).symm.trans (φ b)) w) *
        deriv ((φ a).symm.trans (φ b)) w := by
  have hTw : ((φ a).symm.trans (φ b)) w ∈ ((φ b).symm.trans (φ c)).source := by
    have h2 : (φ a).symm w ∈ (φ b).source := hw.2
    refine ⟨(φ b).map_source h2, ?_⟩
    change (φ b).symm ((φ b) ((φ a).symm w)) ∈ (φ c).source
    rw [(φ b).left_inv h2]
    exact hc
  have h1 := complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth b c _ hTw
  have h2 := complexFibreGlobalChartAt_transition_hasDerivAt C σ hSmooth a b w hw
  have hcomp := h1.comp w h2
  have heq : (((φ a).symm.trans (φ c)) : ℂ → ℂ) =ᶠ[𝓝 w]
      (((φ b).symm.trans (φ c)) ∘ ((φ a).symm.trans (φ b))) := by
    filter_upwards [((φ a).symm.trans (φ b)).open_source.mem_nhds hw] with u hu
    have hu2 : (φ a).symm u ∈ (φ b).source := hu.2
    change (φ c) ((φ a).symm u) = (φ c) ((φ b).symm ((φ b) ((φ a).symm u)))
    rw [(φ b).left_inv hu2]
  exact (hcomp.congr_of_eventuallyEq heq).deriv

/-- The self-transition has derivative one on the chart target. -/
theorem globalTransition_deriv_self (a : ComplexRationalPoint C σ) (w : ℂ)
    (hw : w ∈ (φ a).target) : deriv ((φ a).symm.trans (φ a)) w = 1 := by
  have heq : (((φ a).symm.trans (φ a)) : ℂ → ℂ) =ᶠ[𝓝 w] id := by
    filter_upwards [(φ a).open_target.mem_nhds hw] with u hu
    exact (φ a).right_inv hu
  rw [heq.deriv_eq]
  exact deriv_id w

end Charts

section Sections

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Ls" => arithmeticSerreTarget C L hL
local notation "φ" => complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth
local notation "χ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth L
local notation "χ'" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL)

local instance dualSectionsPointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-- The arithmetic point under a genuine complex point. -/
def auxPoint (p : ComplexRationalPoint C₀ σ) : C.X :=
  (complexFibreι C₀ σ).base (p.val default)

/-- The chosen arithmetic open around `auxPoint p` carrying frames of `omegaAdj` and `L`. -/
def auxOpen (p : ComplexRationalPoint C₀ σ) : C.X.Opens :=
  lineInverseCover (omegaAdj C) (omegaAdj_locallyRankOne C) (auxPoint C σ p) ⊓
    lineInverseCover L hL (auxPoint C σ p)

theorem auxOpen_le (p : ComplexRationalPoint C₀ σ) :
    auxOpen C σ L hL p ≤ lineInverseCover L hL (auxPoint C σ p) := inf_le_right

theorem aux_mem (p : ComplexRationalPoint C₀ σ) :
    p.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ auxOpen C σ L hL p :=
  ⟨((omegaAdj_locallyRankOne C) (auxPoint C σ p)).choose_spec.1,
    (hL (auxPoint C σ p)).choose_spec.1⟩

/-- The chosen arithmetic frame of `omegaAdj` around `auxPoint p`. -/
def auxOmega (p : ComplexRationalPoint C₀ σ) :
    ModuleTrivialOn (omegaAdj C) (auxOpen C σ L hL p) :=
  (lineInverseOriginalCoordinates (omegaAdj C) (omegaAdj_locallyRankOne C)
    (auxPoint C σ p)).mono inf_le_left

/-- The gauge-fixed `L'`-index centered at `p`. -/
def auxSerre (p : ComplexRationalPoint C₀ σ) :
    ComplexFibreLineFrameChartIndex C₀ σ Ls :=
  derivSerreIndex C σ L hL hSmooth Dat p (auxOmega C σ L hL p) (auxPoint C σ p)
    (auxOpen_le C σ L hL p) (aux_mem C σ L hL p)

/-- The companion `L`-index centered at `p` (same chart). -/
def auxBase (p : ComplexRationalPoint C₀ σ) : ComplexFibreLineFrameChartIndex C₀ σ L :=
  derivBaseIndex C σ L hL hSmooth Dat p (auxPoint C σ p) (auxOpen_le C σ L hL p)
    (aux_mem C σ L hL p)

theorem auxSerre_mem (p : ComplexRationalPoint C₀ σ) :
    p.val default ∈ (auxSerre C σ L hL hSmooth Dat p).frameOpen :=
  ⟨Dat.mem p, aux_mem C σ L hL p⟩

theorem auxBase_mem (p : ComplexRationalPoint C₀ σ) :
    p.val default ∈ (auxBase C σ L hL hSmooth Dat p).frameOpen :=
  ⟨Dat.mem p, aux_mem C σ L hL p⟩

theorem auxSerre_mem_source (p : ComplexRationalPoint C₀ σ) :
    p ∈ (χ' (auxSerre C σ L hL hSmooth Dat p)).source :=
  complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (auxSerre C σ L hL hSmooth Dat p)

theorem auxBase_mem_source (p : ComplexRationalPoint C₀ σ) :
    p ∈ (χ (auxBase C σ L hL hSmooth Dat p)).source :=
  complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (auxBase C σ L hL hSmooth Dat p)

theorem auxSerre_zero_mem (p : ComplexRationalPoint C₀ σ) :
    (0 : ℂ) ∈ (χ' (auxSerre C σ L hL hSmooth Dat p)).target := by
  have h := (χ' (auxSerre C σ L hL hSmooth Dat p)).map_source
    (auxSerre_mem_source C σ L hL hSmooth Dat p)
  have hc : (χ' (auxSerre C σ L hL hSmooth Dat p)) p = 0 :=
    complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxSerre C σ L hL hSmooth Dat p)
  rwa [hc] at h

theorem auxSerre_symm_zero (p : ComplexRationalPoint C₀ σ) :
    (χ' (auxSerre C σ L hL hSmooth Dat p)).symm 0 = p := by
  have h := (χ' (auxSerre C σ L hL hSmooth Dat p)).left_inv
    (auxSerre_mem_source C σ L hL hSmooth Dat p)
  have hc : (χ' (auxSerre C σ L hL hSmooth Dat p)) p = 0 :=
    complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxSerre C σ L hL hSmooth Dat p)
  rwa [hc] at h

/-- The basic comparison of gauge-fixed frames at two centers, in terms of the companions. -/
theorem auxSerre_transition (p₀ p : ComplexRationalPoint C₀ σ)
    (hp : p ∈ (χ (auxBase C σ L hL hSmooth Dat p₀)).source) :
    complexLineTransitionAt C₀ σ (auxSerre C σ L hL hSmooth Dat p₀).frame
        (auxSerre C σ L hL hSmooth Dat p).frame p hp.2 (auxSerre_mem C σ L hL hSmooth Dat p) =
      (complexLineTransitionAt C₀ σ (auxBase C σ L hL hSmooth Dat p₀).frame
          (auxBase C σ L hL hSmooth Dat p).frame p hp.2
          (auxBase_mem C σ L hL hSmooth Dat p))⁻¹ *
        deriv ((φ p₀).symm.trans (φ p)) (φ p₀ p) :=
  complexLineTransitionAt_derivSerreFrame C σ L hL hSmooth Dat p₀ p _ _ _ _ _ _ p hp.2
    (auxSerre_mem C σ L hL hSmooth Dat p) hp.1
    (complexFibreGlobalChartAt_mem_source C₀ σ hSmooth p)

/-! ### Forward map -/

section Forward

variable (t : ComplexFibreComplementaryHolomorphicSections C.toProjectiveFlatRelativeCurve σ
  hSmooth L)

theorem comp_analytic (b : ComplexFibreLineFrameChartIndex C₀ σ L) :
    AnalyticOnNhd ℂ (t.val b) (χ b).target := t.property.1 b

theorem comp_law (b b' : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∈ ((χ b).symm.trans (χ b')).source) :
    t.val b w = (complexFibreLineFrameCoefficient C₀ σ hSmooth L b b' w)⁻¹ *
      t.val b' (((χ b).symm.trans (χ b')) w) * deriv ((χ b).symm.trans (χ b')) w :=
  t.property.2.1 b b' w hw

theorem comp_zero (b : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∉ (χ b).target) : t.val b w = 0 := t.property.2.2 b w hw

/-- The value of the forward section in an arbitrary frame of `L'` at a genuine point. -/
def fwdValue (i : ComplexFibreLineFrameChartIndex C₀ σ Ls) (p : ComplexRationalPoint C₀ σ)
    (hp : p.val default ∈ i.frameOpen) : ℂ :=
  complexLineTransitionAt C₀ σ i.frame (auxSerre C σ L hL hSmooth Dat p).frame p hp
      (auxSerre_mem C σ L hL hSmooth Dat p) *
    t.val (auxBase C σ L hL hSmooth Dat p) 0

theorem fwdValue_congr (i : ComplexFibreLineFrameChartIndex C₀ σ Ls)
    {p p' : ComplexRationalPoint C₀ σ} (h : p = p') (hp : p.val default ∈ i.frameOpen)
    (hp' : p'.val default ∈ i.frameOpen) :
    fwdValue C σ L hL hSmooth Dat t i p hp = fwdValue C σ L hL hSmooth Dat t i p' hp' := by
  subst h; rfl

theorem fwdValue_cocycle (i j : ComplexFibreLineFrameChartIndex C₀ σ Ls)
    (p : ComplexRationalPoint C₀ σ) (hi : p.val default ∈ i.frameOpen)
    (hj : p.val default ∈ j.frameOpen) :
    fwdValue C σ L hL hSmooth Dat t i p hi =
      complexLineTransitionAt C₀ σ i.frame j.frame p hi hj *
        fwdValue C σ L hL hSmooth Dat t j p hj := by
  unfold fwdValue
  rw [← mul_assoc, complexLineTransitionAt_comp]

/-- Independence of the auxiliary center: any nearby center `p₀` computes the same value. -/
theorem fwdValue_local (i : ComplexFibreLineFrameChartIndex C₀ σ Ls)
    (p : ComplexRationalPoint C₀ σ) (hp : p.val default ∈ i.frameOpen)
    (p₀ : ComplexRationalPoint C₀ σ) (hp₀ : p ∈ (χ (auxBase C σ L hL hSmooth Dat p₀)).source) :
    fwdValue C σ L hL hSmooth Dat t i p hp =
      complexLineTransitionAt C₀ σ i.frame (auxSerre C σ L hL hSmooth Dat p₀).frame p hp
          hp₀.2 *
        t.val (auxBase C σ L hL hSmooth Dat p₀) (φ p₀ p) := by
  unfold fwdValue
  rw [← complexLineTransitionAt_comp C₀ σ i.frame (auxSerre C σ L hL hSmooth Dat p₀).frame
    (auxSerre C σ L hL hSmooth Dat p).frame p hp hp₀.2 (auxSerre_mem C σ L hL hSmooth Dat p),
    auxSerre_transition C σ L hL hSmooth Dat p₀ p hp₀]
  have hw : φ p₀ p ∈ ((χ (auxBase C σ L hL hSmooth Dat p₀)).symm.trans
      (χ (auxBase C σ L hL hSmooth Dat p))).source := by
    refine ⟨(χ (auxBase C σ L hL hSmooth Dat p₀)).map_source hp₀, ?_⟩
    change (χ (auxBase C σ L hL hSmooth Dat p₀)).symm
      ((χ (auxBase C σ L hL hSmooth Dat p₀)) p) ∈ (χ (auxBase C σ L hL hSmooth Dat p)).source
    rw [(χ (auxBase C σ L hL hSmooth Dat p₀)).left_inv hp₀]
    exact auxBase_mem_source C σ L hL hSmooth Dat p
  have hlaw := comp_law C σ L hSmooth t _ _ _ hw
  have hT : ((χ (auxBase C σ L hL hSmooth Dat p₀)).symm.trans
      (χ (auxBase C σ L hL hSmooth Dat p))) (φ p₀ p) = 0 := by
    change (χ (auxBase C σ L hL hSmooth Dat p)) ((χ (auxBase C σ L hL hSmooth Dat p₀)).symm
      ((χ (auxBase C σ L hL hSmooth Dat p₀)) p)) = 0
    rw [(χ (auxBase C σ L hL hSmooth Dat p₀)).left_inv hp₀]
    exact complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxBase C σ L hL hSmooth Dat p)
  have hcoef := complexFibreLineFrameCoefficient_apply C₀ σ hSmooth L
    (auxBase C σ L hL hSmooth Dat p₀) (auxBase C σ L hL hSmooth Dat p) p hp₀
    (auxBase_mem_source C σ L hL hSmooth Dat p)
  rw [hT] at hlaw
  change t.val _ (φ p₀ p) = (complexFibreLineFrameCoefficient C₀ σ hSmooth L _ _
    ((χ (auxBase C σ L hL hSmooth Dat p₀)) p))⁻¹ * _ * _ at hlaw
  rw [hcoef] at hlaw
  rw [hlaw]
  change _ = _ * (_ * _ * deriv ((φ p₀).symm.trans (φ p)) (φ p₀ p))
  ring

/-- The forward coefficient family on the chart targets of `L'`. -/
def fwdFamily : ComplexFibreLineTargetScalarFamily C₀ σ hSmooth Ls :=
  fun i z => fwdValue C σ L hL hSmooth Dat t i ((χ' i).symm z.val)
    (complexFibreLineFrameChart_target_mem_frameOpen C₀ σ hSmooth _ i z.val z.property)

/-- Extension by zero of the forward coefficients. -/
def fwdRep (i : ComplexFibreLineFrameChartIndex C₀ σ Ls) : ℂ → ℂ := by
  classical
  exact fun z => if hz : z ∈ (χ' i).target then fwdFamily C σ L hL hSmooth Dat t i ⟨z, hz⟩
    else 0

theorem fwdRep_eq (i : ComplexFibreLineFrameChartIndex C₀ σ Ls)
    (z : {z : ℂ // z ∈ (χ' i).target}) :
    fwdRep C σ L hL hSmooth Dat t i z.val = fwdFamily C σ L hL hSmooth Dat t i z := by
  unfold fwdRep
  rw [dif_pos z.property]

theorem fwdRep_analyticOnNhd (i : ComplexFibreLineFrameChartIndex C₀ σ Ls) :
    AnalyticOnNhd ℂ (fwdRep C σ L hL hSmooth Dat t i) (χ' i).target := by
  intro z₀ hz₀
  let p₀ := (χ' i).symm z₀
  let k := auxSerre C σ L hL hSmooth Dat p₀
  let T := (χ' i).symm.trans (χ' k)
  have hz₀T : z₀ ∈ T.source := ⟨hz₀, auxSerre_mem_source C σ L hL hSmooth Dat p₀⟩
  have hTt : T z₀ ∈ (χ (auxBase C σ L hL hSmooth Dat p₀)).target := (T.map_source hz₀T).1
  have hg : AnalyticAt ℂ (fun z => complexFibreLineFrameCoefficient C₀ σ hSmooth Ls i k z *
      t.val (auxBase C σ L hL hSmooth Dat p₀) (T z)) z₀ :=
    (complexFibreLineFrameCoefficient_analyticOnNhd C₀ σ hSmooth Ls i k z₀ hz₀T).mul
      ((comp_analytic C σ L hSmooth t _ (T z₀) hTt).comp
        (complexFibreLineFrameChart_transition_analyticOnNhd C₀ σ hSmooth Ls i k z₀ hz₀T))
  apply hg.congr
  filter_upwards [T.open_source.mem_nhds hz₀T] with z hz
  rw [show fwdRep C σ L hL hSmooth Dat t i z = fwdFamily C σ L hL hSmooth Dat t i ⟨z, hz.1⟩
    from fwdRep_eq C σ L hL hSmooth Dat t i ⟨z, hz.1⟩]
  unfold fwdFamily
  have hz2 : (χ' i).symm z ∈ (χ (auxBase C σ L hL hSmooth Dat p₀)).source := hz.2
  rw [complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth Ls i k z hz]
  exact (fwdValue_local C σ L hL hSmooth Dat t i ((χ' i).symm z) _ p₀ hz2).symm

theorem fwdFamily_descent (i j : ComplexFibreLineFrameChartIndex C₀ σ Ls) (z : ℂ)
    (hz : z ∈ ((χ' i).symm.trans (χ' j)).source) :
    fwdFamily C σ L hL hSmooth Dat t i ⟨z, hz.1⟩ =
      complexFibreLineFrameCoefficient C₀ σ hSmooth Ls i j z *
        fwdFamily C σ L hL hSmooth Dat t j ⟨((χ' i).symm.trans (χ' j)) z,
          (χ' j).map_source hz.2⟩ := by
  unfold fwdFamily
  have hpt : (χ' j).symm (((χ' i).symm.trans (χ' j)) z) = (χ' i).symm z :=
    (χ' j).left_inv hz.2
  rw [fwdValue_congr C σ L hL hSmooth Dat t j hpt _ hz.2.2,
    complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth Ls i j z hz]
  exact fwdValue_cocycle C σ L hL hSmooth Dat t i j _ _ _

/-- The forward family as a smooth line section of `L'`. -/
def fwdSmooth : complexFibreSmoothLineZeroSubmodule C₀ σ hSmooth Ls :=
  ⟨fwdFamily C σ L hL hSmooth Dat t, by
    refine ⟨fun i => ⟨fwdRep C σ L hL hSmooth Dat t i,
      ((fwdRep_analyticOnNhd C σ L hL hSmooth Dat t i).contDiffOn_of_completeSpace).restrict_scalars ℝ,
      fwdRep_eq C σ L hL hSmooth Dat t i⟩, ?_⟩
    intro i j z hz
    exact fwdFamily_descent C σ L hL hSmooth Dat t i j z hz⟩

/-- The forward section is holomorphic. -/
def fwdHol : complexFibreHolomorphicLineZeroSubmodule C₀ σ hSmooth Ls :=
  ⟨fwdSmooth C σ L hL hSmooth Dat t, fun i =>
    ⟨fwdRep C σ L hL hSmooth Dat t i, fwdRep_analyticOnNhd C σ L hL hSmooth Dat t i,
      fwdRep_eq C σ L hL hSmooth Dat t i⟩⟩

end Forward

theorem fwdHol_val_val (t : ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L) :
    (fwdHol C σ L hL hSmooth Dat t).val.val = fwdFamily C σ L hL hSmooth Dat t := rfl

/-- **Forward map**: complementary sections of `L` to holomorphic sections of `L'`. -/
def fwdLinear : ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L →ₗ[ℂ]
    complexFibreHolomorphicLineZeroSubmodule C₀ σ hSmooth Ls where
  toFun := fwdHol C σ L hL hSmooth Dat
  map_add' t u := by
    apply Subtype.ext; apply Subtype.ext
    funext i z
    change fwdValue C σ L hL hSmooth Dat (t + u) i _ _ =
      fwdValue C σ L hL hSmooth Dat t i _ _ + fwdValue C σ L hL hSmooth Dat u i _ _
    unfold fwdValue
    change _ * (t.val _ 0 + u.val _ 0) = _
    ring
  map_smul' a t := by
    apply Subtype.ext; apply Subtype.ext
    funext i z
    change fwdValue C σ L hL hSmooth Dat (a • t) i _ _ =
      a * fwdValue C σ L hL hSmooth Dat t i _ _
    unfold fwdValue
    change _ * (a * t.val _ 0) = _
    ring

/-! ### Backward map -/

section Backward

variable (f : complexFibreHolomorphicLineZeroSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL))

theorem hol_descent (i j : ComplexFibreLineFrameChartIndex C₀ σ Ls) (z : ℂ)
    (hz : z ∈ ((χ' i).symm.trans (χ' j)).source) :
    f.val.val i ⟨z, hz.1⟩ = complexFibreLineFrameCoefficient C₀ σ hSmooth Ls i j z *
      f.val.val j ⟨((χ' i).symm.trans (χ' j)) z, (χ' j).map_source hz.2⟩ :=
  f.val.property.2 i j z hz

theorem hol_rep (i : ComplexFibreLineFrameChartIndex C₀ σ Ls) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (χ' i).target ∧
      ∀ z : {z : ℂ // z ∈ (χ' i).target}, F z.val = f.val.val i z :=
  f.property i

/-- The value of `f` at the center of the gauge-fixed index at `p`. -/
def fval (p : ComplexRationalPoint C₀ σ) : ℂ :=
  f.val.val (auxSerre C σ L hL hSmooth Dat p) ⟨0, auxSerre_zero_mem C σ L hL hSmooth Dat p⟩

/-- The backward coefficient at a point `p` of the frame domain of an `L`-index `b`. -/
def bwdAt (b : ComplexFibreLineFrameChartIndex C₀ σ L) (p : ComplexRationalPoint C₀ σ)
    (hp : p.val default ∈ b.frameOpen) (w : ℂ) : ℂ :=
  (complexLineTransitionAt C₀ σ b.frame (auxBase C σ L hL hSmooth Dat p).frame p hp
      (auxBase_mem C σ L hL hSmooth Dat p))⁻¹ * fval C σ L hL hSmooth Dat f p *
    deriv ((φ b.center).symm.trans (φ p)) w

theorem bwdAt_congr (b : ComplexFibreLineFrameChartIndex C₀ σ L)
    {p p' : ComplexRationalPoint C₀ σ} (h : p = p') (hp : p.val default ∈ b.frameOpen)
    (hp' : p'.val default ∈ b.frameOpen) (w : ℂ) :
    bwdAt C σ L hL hSmooth Dat f b p hp w = bwdAt C σ L hL hSmooth Dat f b p' hp' w := by
  subst h; rfl

/-- The backward coefficient family (extended by zero). -/
def bwdFun (b : ComplexFibreLineFrameChartIndex C₀ σ L) : ℂ → ℂ := by
  classical
  exact fun w => if hw : w ∈ (χ b).target then
    bwdAt C σ L hL hSmooth Dat f b ((χ b).symm w)
      (complexFibreLineFrameChart_target_mem_frameOpen C₀ σ hSmooth L b w hw) w else 0

theorem bwdFun_of_mem (b : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∈ (χ b).target) :
    bwdFun C σ L hL hSmooth Dat f b w = bwdAt C σ L hL hSmooth Dat f b ((χ b).symm w)
      (complexFibreLineFrameChart_target_mem_frameOpen C₀ σ hSmooth L b w hw) w := by
  unfold bwdFun; rw [dif_pos hw]

theorem bwdFun_of_not_mem (b : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∉ (χ b).target) : bwdFun C σ L hL hSmooth Dat f b w = 0 := by
  unfold bwdFun; rw [dif_neg hw]

/-- Independence of the auxiliary center for the backward coefficient. -/
theorem bwdAt_local (b : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∈ (χ b).target) (p₀ : ComplexRationalPoint C₀ σ)
    (hp₀ : (χ b).symm w ∈ (χ (auxBase C σ L hL hSmooth Dat p₀)).source) :
    bwdAt C σ L hL hSmooth Dat f b ((χ b).symm w)
        (complexFibreLineFrameChart_target_mem_frameOpen C₀ σ hSmooth L b w hw) w =
      (complexLineTransitionAt C₀ σ b.frame (auxBase C σ L hL hSmooth Dat p₀).frame
          ((χ b).symm w) hw.2 hp₀.2)⁻¹ *
        f.val.val (auxSerre C σ L hL hSmooth Dat p₀)
          ⟨φ p₀ ((χ b).symm w), (χ' (auxSerre C σ L hL hSmooth Dat p₀)).map_source hp₀⟩ *
        deriv ((φ b.center).symm.trans (φ p₀)) w := by
  set p := (χ b).symm w with hpdef
  have hz : φ p₀ p ∈ ((χ' (auxSerre C σ L hL hSmooth Dat p₀)).symm.trans
      (χ' (auxSerre C σ L hL hSmooth Dat p))).source := by
    refine ⟨(χ' (auxSerre C σ L hL hSmooth Dat p₀)).map_source hp₀, ?_⟩
    change (χ' (auxSerre C σ L hL hSmooth Dat p₀)).symm
      ((χ' (auxSerre C σ L hL hSmooth Dat p₀)) p) ∈ (χ' (auxSerre C σ L hL hSmooth Dat p)).source
    rw [(χ' (auxSerre C σ L hL hSmooth Dat p₀)).left_inv hp₀]
    exact auxSerre_mem_source C σ L hL hSmooth Dat p
  have hdesc := hol_descent C σ L hL hSmooth f _ _ _ hz
  have hT : ((χ' (auxSerre C σ L hL hSmooth Dat p₀)).symm.trans
      (χ' (auxSerre C σ L hL hSmooth Dat p))) (φ p₀ p) = 0 := by
    change (χ' (auxSerre C σ L hL hSmooth Dat p)) ((χ' (auxSerre C σ L hL hSmooth Dat p₀)).symm
      ((χ' (auxSerre C σ L hL hSmooth Dat p₀)) p)) = 0
    rw [(χ' (auxSerre C σ L hL hSmooth Dat p₀)).left_inv hp₀]
    exact complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxSerre C σ L hL hSmooth Dat p)
  have hfp : f.val.val (auxSerre C σ L hL hSmooth Dat p)
      ⟨((χ' (auxSerre C σ L hL hSmooth Dat p₀)).symm.trans
        (χ' (auxSerre C σ L hL hSmooth Dat p))) (φ p₀ p),
        (χ' (auxSerre C σ L hL hSmooth Dat p)).map_source hz.2⟩ =
      fval C σ L hL hSmooth Dat f p := by
    unfold fval
    exact congrArg (f.val.val (auxSerre C σ L hL hSmooth Dat p)) (Subtype.ext hT)
  have hcoef' := complexFibreLineFrameCoefficient_derivSerreIndex C σ L hL hSmooth Dat p₀ p
    (auxOmega C σ L hL p₀) (auxOmega C σ L hL p) (auxPoint C σ p₀) (auxPoint C σ p)
    (auxOpen_le C σ L hL p₀) (auxOpen_le C σ L hL p) (aux_mem C σ L hL p₀)
    (aux_mem C σ L hL p) (φ p₀ p)
  have hcoefL := complexFibreLineFrameCoefficient_apply C₀ σ hSmooth L
    (auxBase C σ L hL hSmooth Dat p₀) (auxBase C σ L hL hSmooth Dat p) p hp₀
    (auxBase_mem_source C σ L hL hSmooth Dat p)
  change complexFibreLineFrameCoefficient C₀ σ hSmooth Ls (auxSerre C σ L hL hSmooth Dat p₀)
      (auxSerre C σ L hL hSmooth Dat p) (φ p₀ p) =
    (complexFibreLineFrameCoefficient C₀ σ hSmooth L (auxBase C σ L hL hSmooth Dat p₀)
      (auxBase C σ L hL hSmooth Dat p) ((χ (auxBase C σ L hL hSmooth Dat p₀)) p))⁻¹ *
      deriv ((φ p₀).symm.trans (φ p)) (φ p₀ p) at hcoef'
  rw [hcoefL] at hcoef'
  have hwb : w ∈ ((φ b.center).symm.trans (φ p₀)).source := ⟨hw.1, hp₀.1⟩
  have hchain := globalTransition_deriv_comp C₀ σ hSmooth b.center p₀ p w hwb
    (complexFibreGlobalChartAt_mem_source C₀ σ hSmooth p)
  have hcoc := complexLineTransitionAt_comp C₀ σ b.frame (auxBase C σ L hL hSmooth Dat p₀).frame
    (auxBase C σ L hL hSmooth Dat p).frame p hw.2 hp₀.2 (auxBase_mem C σ L hL hSmooth Dat p)
  unfold bwdAt
  rw [hchain, ← hcoc]
  change _ = _ * f.val.val (auxSerre C σ L hL hSmooth Dat p₀) ⟨φ p₀ p, hz.1⟩ * _
  rw [hdesc, hfp, hcoef']
  rw [mul_inv]
  have hfv : fval C σ L hL hSmooth Dat f ((χ b).symm w) = fval C σ L hL hSmooth Dat f p := rfl
  have e1 : complexLineTransitionAt C₀ σ b.frame (auxBase C σ L hL hSmooth Dat p₀).frame
      ((χ b).symm w) hw.2 hp₀.2 =
      complexLineTransitionAt C₀ σ b.frame (auxBase C σ L hL hSmooth Dat p₀).frame p hw.2 hp₀.2 :=
    rfl
  have e2 : ((φ b.center).symm.trans (φ p₀)) w = φ p₀ p := rfl
  rw [hfv, e1, e2]
  ring

theorem bwdFun_analyticOnNhd (b : ComplexFibreLineFrameChartIndex C₀ σ L) :
    AnalyticOnNhd ℂ (bwdFun C σ L hL hSmooth Dat f b) (χ b).target := by
  intro w₀ hw₀
  let p₀ := (χ b).symm w₀
  let k := auxSerre C σ L hL hSmooth Dat p₀
  let b₀ := auxBase C σ L hL hSmooth Dat p₀
  let T := (χ b).symm.trans (χ b₀)
  have hw₀T : w₀ ∈ T.source := ⟨hw₀, auxBase_mem_source C σ L hL hSmooth Dat p₀⟩
  obtain ⟨F, hFa, hF⟩ := hol_rep C σ L hL hSmooth f k
  have hTt : T w₀ ∈ (χ' k).target := (T.map_source hw₀T).1
  have hTa := complexFibreLineFrameChart_transition_analyticOnNhd C₀ σ hSmooth L b b₀
  have hg : AnalyticAt ℂ (fun w => (complexFibreLineFrameCoefficient C₀ σ hSmooth L b b₀ w)⁻¹ *
      F (T w) * deriv T w) w₀ :=
    (((complexFibreLineFrameCoefficient_analyticOnNhd C₀ σ hSmooth L b b₀ w₀ hw₀T).inv
      (complexFibreLineFrameCoefficient_ne_zero C₀ σ hSmooth L b b₀ w₀ hw₀T)).mul
      ((hFa (T w₀) hTt).comp (hTa w₀ hw₀T))).mul (hTa.deriv w₀ hw₀T)
  apply hg.congr
  filter_upwards [T.open_source.mem_nhds hw₀T] with w hw
  rw [bwdFun_of_mem C σ L hL hSmooth Dat f b w hw.1,
    bwdAt_local C σ L hL hSmooth Dat f b w hw.1 p₀ hw.2,
    complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth L b b₀ w hw,
    show F (T w) = f.val.val k ⟨T w, (T.map_source hw).1⟩ from hF ⟨T w, (T.map_source hw).1⟩]
  rfl

theorem bwdFun_law (b b' : ComplexFibreLineFrameChartIndex C₀ σ L) (w : ℂ)
    (hw : w ∈ ((χ b).symm.trans (χ b')).source) :
    bwdFun C σ L hL hSmooth Dat f b w =
      (complexFibreLineFrameCoefficient C₀ σ hSmooth L b b' w)⁻¹ *
        bwdFun C σ L hL hSmooth Dat f b' (((χ b).symm.trans (χ b')) w) *
        deriv ((χ b).symm.trans (χ b')) w := by
  have hw' : ((χ b).symm.trans (χ b')) w ∈ (χ b').target := (χ b').map_source hw.2
  have hpt : (χ b').symm (((χ b).symm.trans (χ b')) w) = (χ b).symm w := (χ b').left_inv hw.2
  rw [bwdFun_of_mem C σ L hL hSmooth Dat f b w hw.1,
    bwdFun_of_mem C σ L hL hSmooth Dat f b' _ hw',
    bwdAt_congr C σ L hL hSmooth Dat f b' hpt _ hw.2.2,
    complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth L b b' w hw]
  set p := (χ b).symm w
  have hchain := globalTransition_deriv_comp C₀ σ hSmooth b.center b'.center p w
    ⟨hw.1.1, hw.2.1⟩ (complexFibreGlobalChartAt_mem_source C₀ σ hSmooth p)
  have hcoc := complexLineTransitionAt_comp C₀ σ b.frame b'.frame
    (auxBase C σ L hL hSmooth Dat p).frame p hw.1.2 hw.2.2 (auxBase_mem C σ L hL hSmooth Dat p)
  unfold bwdAt
  rw [hchain, ← hcoc, mul_inv]
  change _ = _ * (_ * _ * deriv ((φ b'.center).symm.trans (φ p))
    (((φ b.center).symm.trans (φ b'.center)) w)) *
    deriv ((φ b.center).symm.trans (φ b'.center)) w
  ring

/-- The backward section, a complementary holomorphic section of `L`. -/
def bwdComp : ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L :=
  ⟨fun b => bwdFun C σ L hL hSmooth Dat f b,
    ⟨fun b => bwdFun_analyticOnNhd C σ L hL hSmooth Dat f b,
      fun b b' w hw => bwdFun_law C σ L hL hSmooth Dat f b b' w hw,
      fun b w hw => bwdFun_of_not_mem C σ L hL hSmooth Dat f b w hw⟩⟩

end Backward

/-! ### The identification -/

theorem bwd_fwd (t : ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L) :
    bwdComp C σ L hL hSmooth Dat (fwdHol C σ L hL hSmooth Dat t) = t := by
  apply Subtype.ext
  funext b w
  change bwdFun C σ L hL hSmooth Dat (fwdHol C σ L hL hSmooth Dat t) b w = t.val b w
  by_cases hw : w ∈ (χ b).target
  · rw [bwdFun_of_mem C σ L hL hSmooth Dat _ b w hw]
    set p := (χ b).symm w
    have hval : fval C σ L hL hSmooth Dat (fwdHol C σ L hL hSmooth Dat t) p =
        t.val (auxBase C σ L hL hSmooth Dat p) 0 := by
      unfold fval
      rw [fwdHol_val_val]
      unfold fwdFamily
      rw [fwdValue_congr C σ L hL hSmooth Dat t _ (auxSerre_symm_zero C σ L hL hSmooth Dat p) _
        (auxSerre_mem C σ L hL hSmooth Dat p)]
      unfold fwdValue
      rw [complexLineTransitionAt_self, one_mul]
    have hwT : w ∈ ((χ b).symm.trans (χ (auxBase C σ L hL hSmooth Dat p))).source :=
      ⟨hw, auxBase_mem_source C σ L hL hSmooth Dat p⟩
    have hT : ((χ b).symm.trans (χ (auxBase C σ L hL hSmooth Dat p))) w = 0 :=
      complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxBase C σ L hL hSmooth Dat p)
    rw [comp_law C σ L hSmooth t b (auxBase C σ L hL hSmooth Dat p) w hwT, hT,
      complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth L b _ w hwT]
    unfold bwdAt
    rw [hval]
    rfl
  · rw [bwdFun_of_not_mem C σ L hL hSmooth Dat _ b w hw, comp_zero C σ L hSmooth t b w hw]

theorem fwd_bwd (f : complexFibreHolomorphicLineZeroSubmodule C₀ σ hSmooth Ls) :
    fwdHol C σ L hL hSmooth Dat (bwdComp C σ L hL hSmooth Dat f) = f := by
  apply Subtype.ext; apply Subtype.ext
  funext i z
  rw [fwdHol_val_val]
  unfold fwdFamily fwdValue
  set p := (χ' i).symm z.val
  have h0 : (0 : ℂ) ∈ (χ (auxBase C σ L hL hSmooth Dat p)).target :=
    auxSerre_zero_mem C σ L hL hSmooth Dat p
  have hval : (bwdComp C σ L hL hSmooth Dat f).val (auxBase C σ L hL hSmooth Dat p) 0 =
      fval C σ L hL hSmooth Dat f p := by
    change bwdFun C σ L hL hSmooth Dat f _ 0 = _
    have hs : (χ (auxBase C σ L hL hSmooth Dat p)).symm 0 = p :=
      auxSerre_symm_zero C σ L hL hSmooth Dat p
    rw [bwdFun_of_mem C σ L hL hSmooth Dat f _ 0 h0,
      bwdAt_congr C σ L hL hSmooth Dat f _ hs _
        (auxBase_mem C σ L hL hSmooth Dat p)]
    unfold bwdAt
    rw [complexLineTransitionAt_self, inv_one, one_mul]
    change _ * deriv ((φ p).symm.trans (φ p)) 0 = _
    rw [globalTransition_deriv_self C₀ σ hSmooth p 0 h0.1, mul_one]
  rw [hval]
  have hz : z.val ∈ ((χ' i).symm.trans (χ' (auxSerre C σ L hL hSmooth Dat p))).source :=
    ⟨z.property, auxSerre_mem_source C σ L hL hSmooth Dat p⟩
  have hdesc := hol_descent C σ L hL hSmooth f i _ z.val hz
  have hT : ((χ' i).symm.trans (χ' (auxSerre C σ L hL hSmooth Dat p))) z.val = 0 :=
    complexFibreLineFrameChart_center C₀ σ hSmooth _ (auxSerre C σ L hL hSmooth Dat p)
  rw [complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth Ls i _ z.val hz] at hdesc
  change _ = f.val.val i ⟨z.val, hz.1⟩
  rw [hdesc]
  unfold fval
  congr 1
  exact congrArg (f.val.val (auxSerre C σ L hL hSmooth Dat p)) (Subtype.ext hT.symm)

/-- **(3), chart level.** Given the derivative frame atlas of `omegaAdj`, the complementary
holomorphic sections of `L` are complex-linearly the holomorphic sections of
`L' = arithmeticSerreTarget C L hL` (in the branch's sense, all frame charts). -/
def complementaryEquivSerreTargetHolomorphic :
    ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L ≃ₗ[ℂ]
      complexFibreHolomorphicLineZeroSubmodule C₀ σ hSmooth Ls :=
  { fwdLinear C σ L hL hSmooth Dat with
    invFun := bwdComp C σ L hL hSmooth Dat
    left_inv := bwd_fwd C σ L hL hSmooth Dat
    right_inv := fwd_bwd C σ L hL hSmooth Dat }

/-- **(3).** Given the derivative frame atlas of `omegaAdj`, the complementary holomorphic
sections of `L` are complex-linearly the integrated `H⁰` of `L'` (any metric data). -/
def complementaryEquivSerreTargetIntegratedH0
    (P : ComplexFibreFiniteFramePartition C₀ σ hSmooth Ls)
    (A : ComplexFibreSmoothAreaDensity C₀ σ hSmooth Ls)
    (H : ComplexFibreSmoothLineCoefficientMetric C₀ σ hSmooth Ls) :
    ComplexFibreComplementaryHolomorphicSections C₀ σ hSmooth L ≃ₗ[ℂ]
      ComplexFibreIntegratedH0 C₀ σ hSmooth Ls P A H :=
  (complementaryEquivSerreTargetHolomorphic C σ L hL hSmooth Dat).trans
    ((LinearEquiv.ofEq _ _ (complexFibreHolomorphicLineZeroSubmodule_eq_ker C₀ σ hSmooth Ls)).trans
      ((complexFibreGlobalKernelEquivOpenKernel C₀ σ hSmooth Ls).trans
        (complexFibreIntegratedH0EquivSmoothKernel C₀ σ hSmooth Ls P A H).symm))

end Sections

end ArithCoh.Jorgenson.DeligneDualLine
