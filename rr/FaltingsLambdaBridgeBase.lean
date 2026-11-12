import FaltingsLambdaBridgeCanonical

/-! # λ-metric bridge (follow-up 41): the canonical analytic fibre coordinate and the base case of `h4`

Follow-up 40 reduced the fibre matching `h4` to its base case `FaltingsFoldFibreMatchingBase`
(the fold's Green point cores of the base carriers `Pow_n ⊗ Tail`, `P_p ⊗ (Pow_n ⊗ Tail)` on the
fibre element of GAGA coordinate `1`, at every `q`), and identified the missing definitional object:
the canonical analytic fibre coordinate of the base carriers relative to their canonical rational
section `1`. This file builds it, adds the corresponding GAGA property, and proves the base case.

**The object** (by the carrier's own recursion, rescaling the fold's coordinates
`actualRRPrimePowerTailPointGreenDatum.coordinate` factor by factor):
* `rrToCanonicalChart q`: the chart change from MDol's chart `complexFibreRRChartAt q` to the
  canonical unit chart at `q`; `cartierRRDerivative … t = d(t ∘ φ_RR⁻¹)(z_q)` for a local section `t`;
* `horizontalSupportScale p hp j`: that derivative for the fold's local equation `t_j` of the support
  point `q_j` (the fold's ideal-fibre coordinate at `q_j` is the coefficient against `[t_j]`, so the
  product is the coefficient of `z_{q_j}`, independent of `t_j`); `primeNegativeScale` (support:
  this; away from the support and vertical: `1`, the fold's coordinate being the value);
  `primePositiveScale` (dual: inverse); `primePowerScale`, `integerPrimeScale`, `finiteListScale`,
  `powerTailScale` (tensor: product);
* **`powerTailCanonicalCoordinate`** (`= powerTailScale • fold coordinate`) and
  **`headCanonicalCoordinate`** (through the associator `headAssocFibre`).

**The GAGA property**: **`FaltingsGagaCanonicalBase`** extends `FaltingsGagaCanonical` by
`base_divisor`/`head_divisor` (the `FoldLine` divisor of a base carrier is the divisor of `1`; it agrees
with the fold's own derivations, `negPowDiv_foldTail`, `posPowDiv_foldTail`) and
`base_coordinate`/`head_coordinate` (the fibre element of GAGA coordinate `1` has canonical coordinate
`1`). No field mentions a metric, a Green function or `κ`.

**The Green computation**:
* `xSigmaResNorm_eq_regularPart`: `ResNorm_RR(q) = exp(Re regPart_q(q)) / |T′(z_q)|`;
* **`cartierRRDerivative_mul_coefficient`**: `|d(t∘φ_RR⁻¹)(z_q)| · coef_t · ResNorm_RR(q) = 1` for the
  fold's Cartier Green coefficient (`coef_t = exp(−Re regPart_q(q)) / |d(t∘φ_can⁻¹)(z_q)|`);
* `xSigmaFibreWeight_add/_neg/_zero/_pointsDivisor` (κ is multiplicative; κ of a reduced divisor);
* **`primeNegative_coefficient`** (`|scale| · coef = κ(Σ_p, q)`: support `ResNorm⁻¹ Π_{k≠j} G(q_k,q)`
  = fold's `otherOriginalGreenProduct`, away `Π_k G(q_k, q)` = `allOriginalGreenProduct`, vertical 1),
  `primePositive_/primePower_/integerPrime_/finiteList_/powerTail_coefficient`;
* `powerTail_coreNorm_of_canonical`, `head_coreNorm_of_canonical`;
* **`FaltingsGagaCanonicalBase.foldFibreMatchingBase`** and the bridge
  **`actualRRGreenLambdaNorm_gaga_scalar_base`** (hypotheses: `Γb : FaltingsGagaCanonicalBase` and the
  normalisation `h0` only).

Caveats (also in THETA_PACKAGE_PLAN.md, follow-up 41): the canonical coordinate is expressed through
the fold's coordinates; that it is the classical canonical coordinate uses the fold's documented
meaning of those coordinates (support: coefficient against `[t_j]`; away: value; `O(p)`: the dual
coordinate through the pairing, independent of the auxiliary choice there; tensor: product) and that
the principal chart of `t_j` contains `q_j` (it does: `q_j ∈ W`). -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open scoped Topology ContDiff
open CategoryTheory ArithCoh.RelativeCanonical ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Theta.LambdaLine.FoldBridge

local macro "baseLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "baseGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "basePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "baseNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "baseFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "baseOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "baseAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Analytic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance baseAnalyticTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance baseAnalyticAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The chart change from MDol's chart `complexFibreRRChartAt q` (the chart of the Theorem-1
data `xSigmaFibreWeight`) to the canonical unit frame chart at `q` (the chart of the Green
function's pole normalisation). -/
def rrToCanonicalChart (q : ComplexRationalPoint C σ) : OpenPartialHomeomorph ℂ ℂ :=
  (complexFibreLineFrameChart C σ hSmooth O (complexFibreRRChartAt (hSmooth := hSmooth) q)).symm.trans
    (complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ q))

theorem rrToCanonicalChart_hasDerivAt (q : ComplexRationalPoint C σ) :
    HasDerivAt (rrToCanonicalChart C σ hSmooth q)
        (deriv (rrToCanonicalChart C σ hSmooth q) (complexFibreRRCentreAt (hSmooth := hSmooth) q))
        (complexFibreRRCentreAt (hSmooth := hSmooth) q) ∧
      deriv (rrToCanonicalChart C σ hSmooth q) (complexFibreRRCentreAt (hSmooth := hSmooth) q) ≠ 0 ∧
      rrToCanonicalChart C σ hSmooth q (complexFibreRRCentreAt (hSmooth := hSmooth) q) =
        complexFibreCutoffLogChartPole C σ hSmooth q ∧
      complexFibreRRCentreAt (hSmooth := hSmooth) q ∈ (rrToCanonicalChart C σ hSmooth q).source := by
  set φ := complexFibreLineFrameChart C σ hSmooth O (complexFibreRRChartAt (hSmooth := hSmooth) q)
  set ψ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ q)
  set T := rrToCanonicalChart C σ hSmooth q
  have hp : q ∈ φ.source := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  set w₀ := φ q
  have hpψ : q ∈ ψ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ q)
  have hw₀t : w₀ ∈ φ.target := φ.map_source hp
  have hw₀T : w₀ ∈ T.source := by
    refine ⟨hw₀t, ?_⟩
    change φ.symm (φ q) ∈ ψ.source
    rw [φ.left_inv hp]; exact hpψ
  have hTw₀ : T w₀ = ψ q := by
    change ψ (φ.symm (φ q)) = ψ q
    rw [φ.left_inv hp]
  obtain ⟨hTa, hTsa⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C σ hSmooth O
    (complexFibreRRChartAt (hSmooth := hSmooth) q) (complexFibreCanonicalUnitFrameChart C σ q)
  have hTd : HasDerivAt T (deriv T w₀) w₀ := (hTa w₀ hw₀T).differentiableAt.hasDerivAt
  have hT0 : deriv T w₀ ≠ 0 := by
    have hTt : T w₀ ∈ T.target := T.map_source hw₀T
    have hSd : HasDerivAt T.symm (deriv T.symm (T w₀)) (T w₀) :=
      (hTsa _ hTt).differentiableAt.hasDerivAt
    have hcomp := hSd.comp w₀ hTd
    have hid : HasDerivAt (T.symm ∘ T) 1 w₀ := by
      refine (hasDerivAt_id w₀).congr_of_eventuallyEq ?_
      filter_upwards [T.open_source.mem_nhds hw₀T] with w hw
      exact T.left_inv hw
    have := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at this; exact zero_ne_one this
  exact ⟨hTd, hT0, hTw₀, hw₀T⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-- **The residue metric in MDol's chart** (`ResNorm_RR`): `exp(Re regPart_q(q)) / |T′(z_q)|`,
with `T` the chart change to the canonical unit chart (where `G_A(q, ·) = |z − z(q)| e^{−Re regPart}`). -/
theorem xSigmaResNorm_eq_regularPart (q : ComplexRationalPoint C σ) :
    xSigmaResNorm (hSmooth := hSmooth) (GA) q =
      Real.exp ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re /
        ‖deriv (rrToCanonicalChart C σ hSmooth q) (complexFibreRRCentreAt (hSmooth := hSmooth) q)‖ := by
  set i := complexFibreRRChartAt (hSmooth := hSmooth) q
  set φ := complexFibreLineFrameChart C σ hSmooth O i
  set ψ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ q)
  set T := rrToCanonicalChart C σ hSmooth q
  have hp : q ∈ φ.source := complexFibreRRChartAt_mem (hSmooth := hSmooth) q
  obtain ⟨hTd, hT0, hTw₀, hw₀T⟩ := rrToCanonicalChart_hasDerivAt C σ hSmooth q
  set w₀ := complexFibreRRCentreAt (hSmooth := hSmooth) q
  have hw₀ : w₀ = φ q := rfl
  set R := complexFibreLogRegularPart C σ hSmooth P A hConnected q
  have hw₀t : w₀ ∈ φ.target := φ.map_source hp
  have hRc : ContinuousAt (fun w => (R.val (φ.symm w)).re) w₀ := by
    have h1 : ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth R.val i.center) w₀ :=
      complexFibreScalarInChart_contDiffAt C σ hSmooth R.val i.center w₀ R.property hw₀t.1
    exact ((Complex.reCLM.contDiff.contDiffAt).comp w₀ h1).continuousAt
  have hRq : (R.val (φ.symm w₀)).re = (R.val q).re := by rw [hw₀, φ.left_inv hp]
  have hdc : ContinuousAt (dslope T w₀) w₀ :=
    continuousAt_dslope_same.2 hTd.differentiableAt
  have hlimg : Tendsto (fun w => Real.exp (R.val (φ.symm w)).re / ‖dslope T w₀ w‖) (𝓝 w₀)
      (𝓝 (Real.exp (R.val q).re / ‖deriv T w₀‖)) := by
    have h1 : Tendsto (fun w => Real.exp (R.val (φ.symm w)).re) (𝓝 w₀)
        (𝓝 (Real.exp (R.val q).re)) := by
      rw [← hRq]; exact (Real.continuous_exp.continuousAt.comp hRc).tendsto
    have h2 : Tendsto (fun w => ‖dslope T w₀ w‖) (𝓝 w₀) (𝓝 ‖deriv T w₀‖) := by
      rw [← dslope_same]; exact (continuous_norm.continuousAt.comp hdc).tendsto
    exact h1.div h2 (norm_ne_zero_iff.2 hT0)
  refine Tendsto.limUnder_eq ?_
  refine (hlimg.mono_left nhdsWithin_le_nhds).congr' ?_
  have hTw₀' : T w₀ = ψ q := hTw₀
  have hTc : Tendsto T (𝓝 w₀) (𝓝 (ψ q)) := by
    have := (hTd.continuousAt).tendsto; rwa [hTw₀'] at this
  have hG := hTc.eventually (complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A
    hConnected q)
  have hqne : ∀ᶠ w in 𝓝 w₀, dslope T w₀ w ≠ 0 := hdc.eventually_ne (by rwa [dslope_same])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds hqne,
    nhdsWithin_le_nhds (T.open_source.mem_nhds hw₀T)] with w hww hwG hwq hwT
  change w ≠ w₀ at hww
  have hψφ : ψ.symm (T w) = φ.symm w := ψ.left_inv hwT.2
  have hsub : T w - ψ q = (w - w₀) * dslope T w₀ w := by
    rw [← hTw₀', ← sub_smul_dslope T w₀ w, smul_eq_mul]
  rw [hψφ] at hwG
  change _ = ‖w - w₀‖ / GA q (φ.symm w)
  rw [hwG]
  change _ = ‖w - w₀‖ / (‖T w - ψ q‖ * Real.exp (-(R.val (φ.symm w)).re))
  rw [hsub, norm_mul, Real.exp_neg]
  have h1 : ‖w - w₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hww)
  have h2 : ‖dslope T w₀ w‖ ≠ 0 := norm_ne_zero_iff.2 hwq
  field_simp

variable (q : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth q)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- **The derivative of a local section `t` in MDol's chart at `q`**: `d(t ∘ φ_RR⁻¹)(z_q)`, where
`t ∘ φ_RR⁻¹ (w)` is the evaluation of `t` at the point of canonical-chart coordinate `T w`. For a
local equation `t` of `q`, this is the coefficient of `z_q` in `t`, i.e. the canonical analytic
coordinate of the class of `t` in the fibre of the ideal of `q`. -/
def cartierRRDerivative (t : ComplexFibreOpenSectionRing C σ W) : ℂ :=
  deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r
    (rrToCanonicalChart C σ hSmooth q w) t) (complexFibreRRCentreAt (hSmooth := hSmooth) q)

/-- **The Green computation at a support point**: `|d(t∘φ_RR⁻¹)(z_q)| · coef_t · ResNorm_RR(q) = 1`
for the fold's Cartier Green coefficient `coef_t = exp(−Re regPart_q(q)) / |d(t∘φ_can⁻¹)(z_q)|`. -/
theorem cartierRRDerivative_mul_coefficient (t : ComplexFibreOpenSectionRing C σ W)
    (hpos : 0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t 0) :
    ‖cartierRRDerivative C σ hSmooth q W i a hW r t‖ *
        complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a hW r t 0 *
        xSigmaResNorm (hSmooth := hSmooth) (GA) q = 1 := by
  set f : ℂ → ℂ := fun z => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a hW r z t
  have hpole := complexFibreCartierGreenNormCoefficient_pole C σ hSmooth P A hConnected q W i a hW r t
  rw [complexFibreCartierGreen_chartPole_eq_zero] at hpole
  rw [hpole] at hpos ⊢
  have hf0 : deriv f 0 ≠ 0 := by
    intro h0
    change 0 < Real.exp _ / ‖deriv f 0‖ at hpos
    rw [h0, norm_zero, div_zero] at hpos
    exact lt_irrefl _ hpos
  have hfd : HasDerivAt f (deriv f 0) 0 :=
    (differentiableAt_of_deriv_ne_zero hf0).hasDerivAt
  obtain ⟨hTd, hT0, hTw₀, -⟩ := rrToCanonicalChart_hasDerivAt C σ hSmooth q
  rw [complexFibreCartierGreen_chartPole_eq_zero] at hTw₀
  rw [← hTw₀] at hfd
  have hcomp := hfd.comp (complexFibreRRCentreAt (hSmooth := hSmooth) q) hTd
  have hlam : cartierRRDerivative C σ hSmooth q W i a hW r t =
      deriv f 0 * deriv (rrToCanonicalChart C σ hSmooth q)
        (complexFibreRRCentreAt (hSmooth := hSmooth) q) := by
    have := hcomp.deriv; rw [hTw₀] at this; exact this
  rw [hlam, xSigmaResNorm_eq_regularPart C σ hSmooth P A hConnected q, norm_mul]
  change ‖deriv f 0‖ * _ * (Real.exp _ / ‖deriv f 0‖) * _ = 1
  have h1 : ‖deriv f 0‖ ≠ 0 := norm_ne_zero_iff.2 hf0
  have h2 : ‖deriv (rrToCanonicalChart C σ hSmooth q) (complexFibreRRCentreAt (hSmooth := hSmooth) q)‖ ≠ 0 :=
    norm_ne_zero_iff.2 hT0
  rw [Real.exp_neg]
  field_simp

end Analytic

section WeightAlgebra

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance baseWeightTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

include hG hR in
open Classical in
/-- The Theorem-1 fibre weight is multiplicative in the divisor. -/
theorem xSigmaFibreWeight_add (D D' : ComplexFibreAnalyticDivisor C σ) (q : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G (D + D') q =
      xSigmaFibreWeight (hSmooth := hSmooth) G D q * xSigmaFibreWeight (hSmooth := hSmooth) G D' q := by
  set T := D.support ∪ D'.support
  have h1 : D.support ⊆ T := Finset.subset_union_left
  have h2 : D'.support ⊆ T := Finset.subset_union_right
  have h3 : (D + D').support ⊆ T := Finsupp.support_add
  rw [xSigmaFibreWeight_eq_of_subset G h3, xSigmaFibreWeight_eq_of_subset G h1,
    xSigmaFibreWeight_eq_of_subset G h2]
  have hne : ∀ y ∈ T.erase q, G y q ≠ 0 := fun y hy =>
    (hG y q (Finset.mem_erase.1 hy).1.symm).ne'
  have hprod : ∏ y ∈ T.erase q, G y q ^ ((D + D') y) =
      (∏ y ∈ T.erase q, G y q ^ (D y)) * ∏ y ∈ T.erase q, G y q ^ (D' y) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    rw [Finsupp.add_apply, zpow_add₀ (hne y hy)]
  rw [hprod, Finsupp.add_apply, neg_add, zpow_add₀ (hR q).ne']
  ring

theorem xSigmaFibreWeight_zero (q : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G 0 q = 1 := by
  classical
  unfold xSigmaFibreWeight
  simp

include hG hR in
theorem xSigmaFibreWeight_pos₀ (D : ComplexFibreAnalyticDivisor C σ) (q : ComplexRationalPoint C σ) :
    0 < xSigmaFibreWeight (hSmooth := hSmooth) G D q := by
  classical
  unfold xSigmaFibreWeight
  refine mul_pos (zpow_pos (hR q) _) (Finset.prod_pos fun y hy => zpow_pos (hG y q ?_) _)
  exact fun h => (Finset.mem_erase.1 hy).1 h.symm

include hG hR in
theorem xSigmaFibreWeight_neg (D : ComplexFibreAnalyticDivisor C σ) (q : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G (-D) q =
      (xSigmaFibreWeight (hSmooth := hSmooth) G D q)⁻¹ := by
  have h := xSigmaFibreWeight_add G hG hR D (-D) q
  rw [add_neg_cancel, xSigmaFibreWeight_zero] at h
  have hpos := xSigmaFibreWeight_pos₀ G hG hR D q
  field_simp
  linarith

theorem pointsDivisor_apply {X : Type*} [DecidableEq X] (L : List X) (y : X) :
    pointsDivisor L y = (L.count y : ℤ) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [pointsDivisor_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]

theorem pointsDivisor_support_subset {X : Type*} [DecidableEq X] (L : List X) :
    (pointsDivisor L).support ⊆ L.toFinset := by
  intro y hy
  rw [Finsupp.mem_support_iff, pointsDivisor_apply] at hy
  rw [List.mem_toFinset]
  by_contra h
  exact hy (by rw [List.count_eq_zero_of_not_mem h]; rfl)

open Classical in
/-- The fibre weight of a reduced divisor `Σ_{y ∈ L} y` (`L` without repetitions). -/
theorem xSigmaFibreWeight_pointsDivisor {L : List (ComplexRationalPoint C σ)} (hL : L.Nodup)
    (q : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G (pointsDivisor L) q =
      xSigmaResNorm (hSmooth := hSmooth) G q ^ (-(if q ∈ L then (1 : ℤ) else 0)) *
        ∏ y ∈ L.toFinset.erase q, G y q := by
  rw [xSigmaFibreWeight_eq_of_subset G (pointsDivisor_support_subset L) q]
  congr 1
  · rw [pointsDivisor_apply]
    split_ifs with h
    · rw [List.count_eq_one_of_mem hL h]; rfl
    · rw [List.count_eq_zero_of_not_mem h]; rfl
  · refine Finset.prod_congr rfl fun y hy => ?_
    rw [pointsDivisor_apply, List.count_eq_one_of_mem hL
      (List.mem_toFinset.1 (Finset.mem_of_mem_erase hy))]
    simp

theorem prod_fin_get_eq_toFinset {X : Type*} [DecidableEq X] {L : List X} (hL : L.Nodup)
    (f : X → ℝ) : ∏ k : Fin L.length, f (L.get k) = ∏ y ∈ L.toFinset, f y := by
  rw [List.prod_toFinset f hL, ← Fin.prod_univ_fun_getElem]
  rfl

end WeightAlgebra

section Fold

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance baseFoldTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance baseFoldAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

section Horizontal
variable (p : (baseLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
local notation "Eₚ" => (baseLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "q[" j "]" => (basePoint% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j
local instance baseFoldIntegral : IsIntegral (Eₚ).D := (baseLines% actualRRPrimeClosure_isIntegral) C p
local notation "d[" j "]" => (baseNorm% actualRRHorizontalPointOriginalGreenData)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)

/-- **The canonical rescaling of the fold's coordinate at a support point** `q_j` of the horizontal
prime `p`: the fold's coordinate of the ideal fibre at `q_j` is the coefficient against the class of
the local equation `t_j` (`cartierGeometricPointCoordinates`), so the canonical analytic coordinate
(coefficient of `z_{q_j}` in MDol's chart) is that coefficient times `d(t_j ∘ φ_RR⁻¹)(z_{q_j})`. -/
def horizontalSupportScale (j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length) : ℂ :=
  cartierRRDerivative C σ hSmooth (q[j]) ((complexFibre C σ).basicOpen (d[j]).1)
    ((complexFibre C σ).basicOpen_le (d[j]).1) (d[j]).1 rfl (d[j]).2.1 (d[j]).2.2.1

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

theorem horizontalSupportScale_mul (j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length) :
    ‖horizontalSupportScale C hregular hdim σ hSmooth P A hConnected p hp j‖ *
      (baseNorm% actualRRHorizontalPointOriginalGreenCoefficient)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) *
      xSigmaResNorm (hSmooth := hSmooth) (GA) (q[j]) = 1 :=
  cartierRRDerivative_mul_coefficient C σ hSmooth P A hConnected (q[j]) _ _ _ rfl _ _
    (d[j]).2.2.2.2.2.2

end Horizontal

omit [IsIntegral C.X] in
theorem datum_cast_coefficient {M : C.X.Modules} {q q' : ComplexRationalPoint C σ} (e : q' = q)
    (d : (baseGreen% ActualRRPointGreenDatum) C σ M q') :
    (baseGreen% ActualRRPointGreenDatum.coefficient) (e ▸ d) =
      (baseGreen% ActualRRPointGreenDatum.coefficient) d := by
  subst e; rfl

open Classical in
/-- **The canonical rescaling of the fold's coordinate on the fibre of `O(−p)` at `q`**:
`d(t_j ∘ φ_RR⁻¹)(z_q)` at a support point `q = q_j` of a horizontal `p`; `1` away from the support
(the fold's coordinate is the value there) and for vertical `p` (unit coordinate). -/
def primeNegativeScale (p : (baseLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) : ℂ :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    letI : IsIntegral ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (baseLines% actualRRPrimeClosure_isIntegral) C p
    if h : ∃ j : Fin (primeHorizontalOrderedPoints C
        ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ).length,
        (basePoint% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j = q then
      horizontalSupportScale C hregular hdim σ hSmooth P A hConnected p hp (Classical.choose h)
    else 1
  else 1

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

open Classical in
theorem primeNegative_coefficient (p : (baseLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    ‖primeNegativeScale C hregular hdim σ hSmooth P A hConnected p q‖ *
      (baseGreen% ActualRRPointGreenDatum.coefficient)
        ((baseGreen% actualRRPrimeNegativePointGreenDatum) C hregular hdim σ hSmooth P A hConnected
        p q) =
      xSigmaFibreWeight (hSmooth := hSmooth) (GA)
        (pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p)) q := by
  by_cases hp : (C.f p.1).asIdeal = ⊥
  · rw [(baseGreen% actualRRPrimeNegativePointGreenDatum.eq_1)]
    simp only [primeNegativeScale, dif_pos hp]
    rw [(baseGreen% actualRRHorizontalNegativePointGreenDatum.eq_1)]
    letI : IsIntegral ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (baseLines% actualRRPrimeClosure_isIntegral) C p
    by_cases h : ∃ j : Fin (primeHorizontalOrderedPoints C
        ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ).length,
        (basePoint% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j = q
    · rw [dif_pos h, dif_pos h]
      simp only [datum_cast_coefficient]
      rw [(baseGreen% actualRRHorizontalSupportPointGreenDatum.eq_1)]
      dsimp only
      have hj := Classical.choose_spec h
      set j := Classical.choose h
      have hmul := horizontalSupportScale_mul C hregular hdim σ hSmooth P A hConnected p hp j
      rw [(baseFibre% actualRRHorizontalAffine_otherOriginalGreenProduct.eq_1)]
      rw [hj] at hmul ⊢
      have hL := (baseOrdered% primeHorizontalOrderedPoints_nodup) C
        ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ
      have hqL : q ∈ primeHorizontalOrderedPoints C
          ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ :=
        hj ▸ List.get_mem _ _
      rw [actualRRPrimeComplexPoints_divisor C hregular hdim σ p hp,
        xSigmaFibreWeight_pointsDivisor (GA) hL q, if_pos hqL]
      have hprod : (∏ k : Fin (primeHorizontalOrderedPoints C
            ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ).length,
          if (basePoint% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ k = q then (1 : ℝ)
          else GA ((basePoint% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ k) q) =
          ∏ y ∈ (List.toFinset (α := ComplexRationalPoint C σ) (primeHorizontalOrderedPoints C
            ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ)).erase q,
            GA y q := by
        refine (prod_fin_get_eq_toFinset (X := ComplexRationalPoint C σ) hL
          (fun y => if y = q then (1 : ℝ) else GA y q)).trans ?_
        refine (Finset.prod_erase _ (f := fun y => if y = q then (1 : ℝ) else GA y q) (a := q)
          (by simp)).symm.trans ?_
        exact Finset.prod_congr rfl fun y hy => if_neg (Finset.mem_erase.1 hy).1
      rw [hprod, zpow_neg, zpow_one, ← mul_assoc]
      have hR := ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected q
      congr 1
      field_simp
      linarith
    · rw [dif_neg h, dif_neg h]
      dsimp only
      rw [(baseAway% actualRRHorizontalAffine_allOriginalGreenProduct.eq_1)]
      have hL := (baseOrdered% primeHorizontalOrderedPoints_nodup) C
        ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ
      have hqL : q ∉ primeHorizontalOrderedPoints C
          ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ := by
        intro hm
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
        exact h ⟨j, hj⟩
      rw [actualRRPrimeComplexPoints_divisor C hregular hdim σ p hp,
        xSigmaFibreWeight_pointsDivisor (GA) hL q, if_neg hqL, neg_zero, zpow_zero, one_mul,
        norm_one, one_mul, Finset.erase_eq_of_notMem (by simpa using hqL)]
      exact prod_fin_get_eq_toFinset (X := ComplexRationalPoint C σ) hL (fun y => GA y q)
  · rw [(baseGreen% actualRRPrimeNegativePointGreenDatum.eq_1)]
    simp only [primeNegativeScale, dif_neg hp]
    rw [actualRRPrimeComplexPoints_vertical C hregular hdim σ p hp, pointsDivisor_nil,
      xSigmaFibreWeight_zero, norm_one, one_mul]
    rfl

local notation "coef(" d ")" => (baseGreen% ActualRRPointGreenDatum.coefficient) d
local notation "Σₚ[" p "]" => pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p)
local notation "κA" => xSigmaFibreWeight (hSmooth := hSmooth) (GA)

/-- On `O(p)` the canonical coordinate is dual to the one of `O(−p)` (the fold's coordinate of
`O(p)` is forced by the pairing `O(−p) ⊗ O(p) ≅ O`), so the rescaling is inverted. -/
def primePositiveScale (p : (baseLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) : ℂ :=
  (primeNegativeScale C hregular hdim σ hSmooth P A hConnected p q)⁻¹

/-- Signed powers: one factor per tensor factor of the fold's `actualRRPrimePower`. -/
def primePowerScale (p : (baseLines% actualRRPrime) C) (positive : Bool) :
    ℕ → ComplexRationalPoint C σ → ℂ
  | 0, _ => 1
  | n + 1, q => (if positive then primePositiveScale C hregular hdim σ hSmooth P A hConnected p q
      else primeNegativeScale C hregular hdim σ hSmooth P A hConnected p q) *
      primePowerScale p positive n q

/-- Integer coefficients, following `actualRRIntegerPrimeSheaf`. -/
def integerPrimeScale (p : (baseLines% actualRRPrime) C) : ℤ → ComplexRationalPoint C σ → ℂ
  | .ofNat n, q => primePowerScale C hregular hdim σ hSmooth P A hConnected p true n q
  | .negSucc n, q => primePowerScale C hregular hdim σ hSmooth P A hConnected p false (n + 1) q

/-- The finite tail, following `actualRRFiniteSheafList`. -/
def finiteListScale (a : (baseLines% actualRRPrime) C →₀ ℤ) :
    List ((baseLines% actualRRPrime) C) → ComplexRationalPoint C σ → ℂ
  | [], _ => 1
  | p :: ps, q => integerPrimeScale C hregular hdim σ hSmooth P A hConnected p (a p) q *
      finiteListScale a ps q

/-- The power-tail carrier `Pow ⊗ Tail`. -/
def powerTailScale (p : (baseLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) : ℂ :=
  primePowerScale C hregular hdim σ hSmooth P A hConnected p positive n q *
    finiteListScale C hregular hdim σ hSmooth P A hConnected a ps q

omit [IsIntegral C.X] in
theorem κA_add (D D' : ComplexRationalPoint C σ →₀ ℤ) (q : ComplexRationalPoint C σ) :
    κA (D + D') q = κA D q * κA D' q :=
  xSigmaFibreWeight_add (GA) (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C σ hSmooth P A hConnected)
    (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected) D D' q

omit [IsIntegral C.X] in
theorem κA_neg (D : ComplexRationalPoint C σ →₀ ℤ) (q : ComplexRationalPoint C σ) :
    κA (-D) q = (κA D q)⁻¹ :=
  xSigmaFibreWeight_neg (GA) (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C σ hSmooth P A hConnected)
    (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected) D q

omit [IsIntegral C.X] in
theorem κA_pos (D : ComplexRationalPoint C σ →₀ ℤ) (q : ComplexRationalPoint C σ) : 0 < κA D q :=
  xSigmaFibreWeight_pos₀ (GA) (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C σ hSmooth P A hConnected)
    (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected) D q

theorem primePositive_coefficient (p : (baseLines% actualRRPrime) C) (q : ComplexRationalPoint C σ) :
    ‖primePositiveScale C hregular hdim σ hSmooth P A hConnected p q‖ *
      coef((baseGreen% actualRRPrimePositivePointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p q) = κA (-Σₚ[p]) q := by
  rw [(baseGreen% actualRRPrimePositivePointGreenDatum.eq_1)]
  dsimp only
  rw [primePositiveScale, norm_inv, κA_neg, ← primeNegative_coefficient, mul_inv]

theorem primePower_coefficient (p : (baseLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    ‖primePowerScale C hregular hdim σ hSmooth P A hConnected p positive n q‖ *
      coef((baseGreen% actualRRPrimePowerPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p positive n q) =
      κA (-((n : ℤ) • (if positive then Σₚ[p] else -Σₚ[p]))) q := by
  induction n with
  | zero =>
    rw [(baseGreen% actualRRPrimePowerPointGreenDatum.eq_1)]
    simp only [primePowerScale, norm_one, one_mul, Nat.cast_zero, zero_smul, neg_zero,
      xSigmaFibreWeight_zero]
    rfl
  | succ n ih =>
    rw [(baseGreen% actualRRPrimePowerPointGreenDatum.eq_2)]
    rw [(baseGreen% actualRRTensorPointGreenDatum.eq_1)]
    cases positive
    · dsimp only
      simp only [primePowerScale, Bool.false_eq_true, if_false, norm_mul] at ih ⊢
      calc _ = (‖primeNegativeScale C hregular hdim σ hSmooth P A hConnected p q‖ *
              coef((baseGreen% actualRRPrimeNegativePointGreenDatum) C hregular hdim σ hSmooth P A
                hConnected p q)) *
            (‖primePowerScale C hregular hdim σ hSmooth P A hConnected p false n q‖ *
              coef((baseGreen% actualRRPrimePowerPointGreenDatum) C hregular hdim σ hSmooth P A
                hConnected p false n q)) := by ring
        _ = κA (Σₚ[p]) q * κA (-((n : ℤ) • -Σₚ[p])) q := by rw [primeNegative_coefficient, ih]
        _ = _ := by
          rw [← κA_add]
          congr 1
          rw [Nat.cast_succ, add_smul, one_smul]
          abel
    · dsimp only
      simp only [primePowerScale, if_true, norm_mul] at ih ⊢
      calc _ = (‖primePositiveScale C hregular hdim σ hSmooth P A hConnected p q‖ *
              coef((baseGreen% actualRRPrimePositivePointGreenDatum) C hregular hdim σ hSmooth P A
                hConnected p q)) *
            (‖primePowerScale C hregular hdim σ hSmooth P A hConnected p true n q‖ *
              coef((baseGreen% actualRRPrimePowerPointGreenDatum) C hregular hdim σ hSmooth P A
                hConnected p true n q)) := by ring
        _ = κA (-Σₚ[p]) q * κA (-((n : ℤ) • Σₚ[p])) q := by rw [primePositive_coefficient, ih]
        _ = _ := by
          rw [← κA_add]
          congr 1
          rw [Nat.cast_succ, add_smul, one_smul]
          abel

theorem integerPrime_coefficient (p : (baseLines% actualRRPrime) C) (z : ℤ)
    (q : ComplexRationalPoint C σ) :
    ‖integerPrimeScale C hregular hdim σ hSmooth P A hConnected p z q‖ *
      coef((baseGreen% actualRRIntegerPrimePointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p z q) = κA (-(z • Σₚ[p])) q := by
  cases z with
  | ofNat n =>
    rw [(baseGreen% actualRRIntegerPrimePointGreenDatum.eq_1), integerPrimeScale,
      primePower_coefficient, if_pos rfl]
    rfl
  | negSucc n =>
    rw [(baseGreen% actualRRIntegerPrimePointGreenDatum.eq_2), integerPrimeScale,
      primePower_coefficient, if_neg (by decide), Int.negSucc_eq, smul_neg, neg_smul]
    push_cast
    rfl

theorem finiteList_coefficient (a : (baseLines% actualRRPrime) C →₀ ℤ) :
    ∀ (ps : List ((baseLines% actualRRPrime) C)) (q : ComplexRationalPoint C σ),
    ‖finiteListScale C hregular hdim σ hSmooth P A hConnected a ps q‖ *
      coef((baseGreen% actualRRFiniteSheafListPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected a ps q) = κA (-(foldTailDivisor C hregular hdim σ a ps)) q
  | [], q => by
    rw [(baseGreen% actualRRFiniteSheafListPointGreenDatum.eq_1), finiteListScale,
      foldTailDivisor_nil, neg_zero, xSigmaFibreWeight_zero, norm_one, one_mul]
    rfl
  | p :: ps, q => by
    rw [(baseGreen% actualRRFiniteSheafListPointGreenDatum.eq_2),
      (baseGreen% actualRRTensorPointGreenDatum.eq_1), finiteListScale, foldTailDivisor_cons,
      neg_add, κA_add, ← integerPrime_coefficient, ← finiteList_coefficient a ps q, norm_mul]
    dsimp only
    ring

theorem powerTail_coefficient (p : (baseLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    ‖powerTailScale C hregular hdim σ hSmooth P A hConnected p positive n a ps q‖ *
      coef((baseGreen% actualRRPrimePowerTailPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p positive n a ps q) =
      κA (-((n : ℤ) • (if positive then Σₚ[p] else -Σₚ[p]) +
        foldTailDivisor C hregular hdim σ a ps)) q := by
  rw [(baseGreen% actualRRPrimePowerTailPointGreenDatum.eq_1),
    (baseGreen% actualRRTensorPointGreenDatum.eq_1), powerTailScale, neg_add, κA_add,
    ← primePower_coefficient, ← finiteList_coefficient, norm_mul]
  dsimp only
  ring

/-- **The canonical analytic fibre coordinate of the power-tail carrier `Pow ⊗ Tail` at `q`**:
the fold's coordinate (`actualRRPrimePowerTailPointGreenDatum`, built by the recursion of the
carrier: ideal fibre at a support point = coefficient against the local equation `t_j`; away = the
value; `O(p)` = dual through `O(−p) ⊗ O(p) ≅ O`; tensor = product) rescaled factor by factor by
`powerTailScale` (support point: `d(t_j ∘ φ_RR⁻¹)(z_q)`; dual: inverse; tensor: product). It is the
coefficient of `z_q^{−E(q)}` (MDol's chart `complexFibreRRChartAt q`) of a local section written
against the carrier's canonical rational section `1`; it mentions no metric and no Green function
(the Green-chosen equation `t_j` cancels between the fold's coordinate and its rescaling). -/
def powerTailCanonicalCoordinate (p : (baseLines% actualRRPrime) C) (positive : Bool) (n : ℕ)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (sheafTensor ((baseLines% actualRRPrimePower) C hregular hdim p positive n)
        ((baseLines% actualRRFiniteSheafList) C hregular hdim a ps))) q.val →ₗ[ℂ] ℂ :=
  powerTailScale C hregular hdim σ hSmooth P A hConnected p positive n a ps q •
    ((baseGreen% ActualRRPointGreenDatum.coordinate)
      ((baseGreen% actualRRPrimePowerTailPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p positive n a ps q)).toLinearMap

/-- **The Green computation on the power-tail carrier**: the fold's Green point core of the fibre
element of canonical coordinate `1` is the Theorem-1 weight `κ(E, q)` of the carrier's divisor
`E = n·(±Σ_p) + Σ_{p'} a(p')·Σ_{p'}`. -/
theorem powerTail_coreNorm_of_canonical (p : (baseLines% actualRRPrime) C) (positive : Bool)
    (n : ℕ) (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C))
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (sheafTensor ((baseLines% actualRRPrimePower) C hregular hdim p positive n)
        ((baseLines% actualRRFiniteSheafList) C hregular hdim a ps))) q.val)
    (hc : powerTailCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected
      p positive n a ps q v = 1)
    {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : E = (n : ℤ) • (if positive then Σₚ[p] else -Σₚ[p]) +
      foldTailDivisor C hregular hdim σ a ps) :
    coreNorm (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected
      p positive n a ps q) v = κA E q := by
  have key := powerTail_coefficient C hregular hdim σ hSmooth P A hConnected p positive n a ps q
  rw [← hE, κA_neg] at key
  set c := (baseGreen% ActualRRPointGreenDatum.coordinate)
      ((baseGreen% actualRRPrimePowerTailPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p positive n a ps q)
  set sc := powerTailScale C hregular hdim σ hSmooth P A hConnected p positive n a ps q
  set H := coef((baseGreen% actualRRPrimePowerTailPointGreenDatum) C hregular hdim σ hSmooth P A
        hConnected p positive n a ps q)
  have hnorm : coreNorm (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected
      p positive n a ps q) v = ‖c v‖ / H :=
    geometricFibreWeightedHermitianCore_norm _ q.val c H
      ((baseGreen% ActualRRPointGreenDatum.coefficient_pos)
        ((baseGreen% actualRRPrimePowerTailPointGreenDatum) C hregular hdim σ hSmooth P A
          hConnected p positive n a ps q)) v
  have hc' : sc * c v = 1 := hc
  have hcn : ‖sc‖ * ‖c v‖ = 1 := by rw [← norm_mul, hc', norm_one]
  have hκ := κA_pos C σ hSmooth P A hConnected E q
  rw [hnorm]
  have hH : H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at key; exact (inv_ne_zero hκ.ne') key.symm
  have hs : ‖sc‖ ≠ 0 := by intro h0; rw [h0, zero_mul] at hcn; exact zero_ne_one hcn
  have hcv : ‖c v‖ = ‖sc‖⁻¹ := by field_simp; linarith
  have h1 : ‖sc‖ * H * κA E q = 1 := by rw [key]; exact inv_mul_cancel₀ hκ.ne'
  rw [hcv, div_eq_iff hH]
  apply inv_eq_of_mul_eq_one_right
  rw [← h1]; ring

/-- The associator `P_p ⊗ (Pow_n ⊗ Tail) ≅ Pow_{n+1} ⊗ Tail` on the fibre at `q` (the same map as in
`actualRRHorizontalHeadUpperCore`). -/
def headAssocFibre (p : (baseLines% actualRRPrime) C) (a : (baseLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ) (q : ComplexRationalPoint C σ) :
    GeometricComplexPointFibre (complexLine C σ
        (actualRRHorizontalHeadUpperLine C hregular hdim p true a ps n)) q.val ≃ₗ[ℂ]
      GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        (sheafTensor ((baseLines% actualRRPrimePower) C hregular hdim p true (n + 1))
          ((baseLines% actualRRFiniteSheafList) C hregular hdim a ps))) q.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso
        ((baseLines% actualRRPrimePositive) C hregular hdim p)
        ((baseLines% actualRRPrimePower) C hregular hdim p true n)
        ((baseLines% actualRRFiniteSheafList) C hregular hdim a ps)
        ((baseLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
        ((baseLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
        ((baseLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps)).symm))).toLinearEquiv

/-- **The canonical analytic fibre coordinate of the head carrier `P_p ⊗ (Pow_n ⊗ Tail)`**: that of
`Pow_{n+1} ⊗ Tail` through the associator (which preserves the canonical rational section `1`). -/
def headCanonicalCoordinate (p : (baseLines% actualRRPrime) C)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    GeometricComplexPointFibre (complexLine C σ
        (actualRRHorizontalHeadUpperLine C hregular hdim p true a ps n)) q.val →ₗ[ℂ] ℂ :=
  (powerTailCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected p true (n + 1) a ps q) ∘ₗ
    (headAssocFibre C hregular hdim σ p a ps n q).toLinearMap

theorem head_coreNorm_of_canonical (p : (baseLines% actualRRPrime) C)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (q : ComplexRationalPoint C σ)
    (v : GeometricComplexPointFibre (complexLine C σ
        (actualRRHorizontalHeadUpperLine C hregular hdim p true a ps n)) q.val)
    (hc : headCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected p a ps n q v = 1)
    {E : ComplexRationalPoint C σ →₀ ℤ}
    (hE : E = ((n + 1 : ℕ) : ℤ) • Σₚ[p] + foldTailDivisor C hregular hdim σ a ps) :
    coreNorm (actualRRHorizontalHeadUpperCore C hregular hdim σ hSmooth P A hConnected
      p true a ps n q) v = κA E q := by
  change coreNorm (coreWeightedHermitian (headAssocFibre C hregular hdim σ p a ps n q)
    (actualRRPrimePowerTailPointCore C hregular hdim σ hSmooth P A hConnected
      p true (n + 1) a ps q) 1 zero_lt_one) v = _
  rw [coreWeightedHermitian_norm, div_one]
  have hc' : powerTailCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected p true (n + 1)
      a ps q (headAssocFibre C hregular hdim σ p a ps n q v) = 1 := hc
  have hE' : E = ((n + 1 : ℕ) : ℤ) • (if true then Σₚ[p] else -Σₚ[p]) +
      foldTailDivisor C hregular hdim σ a ps := by rw [hE, if_pos rfl]
  exact powerTail_coreNorm_of_canonical C hregular hdim σ hSmooth P A hConnected p true (n + 1)
    a ps q (headAssocFibre C hregular hdim σ p a ps n q v) hc' hE'

end Fold

/-! ## GAGA with the canonical fibre coordinate on the base carriers -/

section Structure

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
variable [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
local instance baseStructTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]

local notation "Tail[" a "," ps "]" => (baseLines% actualRRFiniteSheafList) C hregular hdim a ps
local notation "Pow[" p "," s "," n "]" => (baseLines% actualRRPrimePower) C hregular hdim p s n
local notation "Qₚ[" p "]" => (baseLines% actualRRPrimePositive) C hregular hdim p
local notation "Σₚ[" p "]" => pointsDivisor (actualRRPrimeComplexPoints C hregular hdim σ p)
local notation "hPT[" p "," s "," n "," a "," ps "]" =>
  pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
    ((baseLines% actualRRPrimePower_locallyRankOne) C hregular hdim p s n)
    ((baseLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps))
local notation "hHT[" p "," n "," a "," ps "]" =>
  pullback_locallyRankOne (complexFibreι C σ) _ (sheafTensor_locallyRankOne _ _
    ((baseLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
    (sheafTensor_locallyRankOne _ _
      ((baseLines% actualRRPrimePower_locallyRankOne) C hregular hdim p true n)
      ((baseLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim a ps)))

/-- **GAGA with the canonical analytification of the fibres of the base carriers** (refinement of
`FaltingsGagaCanonical`, follow-up 41).

The fold's base carriers are `Pow_n ⊗ Tail` (negative power tails) and `P_p ⊗ (Pow_n ⊗ Tail)`
(positive heads), each with its canonical rational section `1` (tensor products of the sections `1`
of `O(∓p)`; for `O(−p) ⊂ O` it is the function `1`). GAGA identifies the analytification of such a
line with `O(E)` sending `1 ↦ 1`, `E` the divisor of `1`, and the fibre comparison
`eQ : N|_q ≅ ℂ` of `delta` is then the coefficient of `z_q^{−E(q)}` (MDol's chart at `q`) of a local
section written against `1`. The extra fields state exactly this, on the base carriers:

* `base_divisor`, `head_divisor`: the analytic divisor `E` attached to a base carrier by `FoldLine` is
  the divisor of `1` (`n·(∓Σ_p) + Σ_{p'} a(p')·Σ_{p'}`; this is the divisor the fold's own derivations
  `foldLine_powerNeg`, `foldLine_positiveStep` produce, `negPowDiv_foldTail`, `posPowDiv_foldTail`);
* `base_coordinate`, `head_coordinate`: the fibre element of GAGA coordinate `1` has canonical
  analytic coordinate `1` (`powerTailCanonicalCoordinate`, `headCanonicalCoordinate`), i.e.
  `eQ = ` the canonical coordinate.

No field mentions a metric, a Green function or `κ`; the coordinates are linear algebra of local
sections in MDol's chart. Unlike `fibre_natural`, they fix the `ℂˣ`-normalisation of `eQ`
(`FaltingsGagaDeltaFunctor.rescale` is not a symmetry of them): this is the content of "the canonical
analytification" that `h4` needs. -/
structure FaltingsGagaCanonicalBase (d : InsertionData (ComplexRationalPoint C σ) AL AΩ)
    extends FaltingsGagaCanonical C σ hregular hdim d where
  /-- The divisor of the canonical section of a negative power tail. -/
  base_divisor : ∀ (p : (baseLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (E : ComplexRationalPoint C σ →₀ ℤ),
    FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E →
      E = foldTailDivisor C hregular hdim σ a ps - (n : ℤ) • Σₚ[p]
  /-- The divisor of the canonical section of a positive head. -/
  head_divisor : ∀ (p : (baseLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (E : ComplexRationalPoint C σ →₀ ℤ),
    FoldLine C hregular hdim σ
      (complexLine C σ (sheafTensor (Qₚ[p]) (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E →
      E = foldTailDivisor C hregular hdim σ a ps + ((n + 1 : ℕ) : ℤ) • Σₚ[p]
  /-- The GAGA fibre coordinate of a negative power tail is the canonical analytic coordinate. -/
  base_coordinate : ∀ (p : (baseLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E)
    (q : ComplexRationalPoint C σ),
    powerTailCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected p false n a ps q
      (foldFibreOne toGaga (complexLine C σ (sheafTensor (Pow[p,false,n]) (Tail[a,ps]))) E
        (hPT[p,false,n,a,ps]) h q) = 1
  /-- The GAGA fibre coordinate of a positive head is the canonical analytic coordinate. -/
  head_coordinate : ∀ (p : (baseLines% actualRRPrime) C) (_hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ)
    (E : ComplexRationalPoint C σ →₀ ℤ)
    (h : FoldLine C hregular hdim σ
      (complexLine C σ (sheafTensor (Qₚ[p]) (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E)
    (q : ComplexRationalPoint C σ),
    headCanonicalCoordinate C hregular hdim σ hSmooth P A hConnected p a ps n q
      (foldFibreOne toGaga
        (complexLine C σ (sheafTensor (Qₚ[p]) (sheafTensor (Pow[p,true,n]) (Tail[a,ps])))) E
        (hHT[p,n,a,ps]) h q) = 1

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The divisor of `base_divisor` is the one the fold's own derivation produces
(`foldLine_powerNeg` over `foldLine_tail`). -/
theorem negPowDiv_foldTail (p : (baseLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ) :
    letI : IsIntegral ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (baseLines% actualRRPrimeClosure_isIntegral) C p
    negPowDiv (X := ComplexRationalPoint C σ) (foldTailDivisor C hregular hdim σ a ps)
        (primeHorizontalOrderedPoints C ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ) n =
      foldTailDivisor C hregular hdim σ a ps - (n : ℤ) • Σₚ[p] := by
  rw [negPowDiv_eq, actualRRPrimeComplexPoints_divisor C hregular hdim σ p hp]

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- The divisor of `head_divisor` is the one the fold's own derivation produces
(`foldLine_positiveStep` over `foldLine_powerPos`, `foldLine_tail`). -/
theorem posPowDiv_foldTail (p : (baseLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
    (a : (baseLines% actualRRPrime) C →₀ ℤ) (ps : List ((baseLines% actualRRPrime) C)) (n : ℕ) :
    letI : IsIntegral ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp).D :=
      (baseLines% actualRRPrimeClosure_isIntegral) C p
    posPowDiv (X := ComplexRationalPoint C σ) (foldTailDivisor C hregular hdim σ a ps)
        (primeHorizontalOrderedPoints C ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ) n +
        pointsDivisor (X := ComplexRationalPoint C σ)
          (primeHorizontalOrderedPoints C ((baseLines% actualRRHorizontalCartier) C hregular hdim p hp) σ) =
      foldTailDivisor C hregular hdim σ a ps + ((n + 1 : ℕ) : ℤ) • Σₚ[p] := by
  rw [posPowDiv_eq, actualRRPrimeComplexPoints_divisor C hregular hdim σ p hp]
  push_cast
  rw [add_smul, one_smul, add_assoc]

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "dA" => xSigmaInsertionData C σ hSmooth (GA)
  (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C σ hSmooth P A hConnected)
  (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected)

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- **The base case of the fibre matching from the canonical analytification** (the Green
computation): for the Theorem-1 data of `X_σ` with the fold's Green function `G_A`, the canonical
fibre coordinate of GAGA on the base carriers gives `FaltingsFoldFibreMatchingBase`. At a support
point `q = q_j` of `p` the factor of `O(−p)` contributes
`|d(t_j∘φ_RR⁻¹)(z_q)| · coef_{t_j} · Π_{k≠j} G(q_k, q) = ResNorm_RR(q)^{−1} Π_{k≠j} G(q_k, q)`
(`cartierRRDerivative_mul_coefficient`: `coef_t = e^{−Re regPart_q(q)}/|d(t∘φ_can⁻¹)|`,
`ResNorm_RR = e^{Re regPart_q(q)}/|T′|`), away from the support `Π_k G(q_k, q)`; duals invert, tensors
multiply (`powerTail_coefficient`), and this is `κ(−E, q) = κ(E, q)⁻¹`. -/
theorem FaltingsGagaCanonicalBase.foldFibreMatchingBase [ConnectedSpace (ComplexRationalPoint C σ)]
    (Γb : FaltingsGagaCanonicalBase C σ hSmooth P A hConnected hregular hdim (dA)) :
    FaltingsFoldFibreMatchingBase C σ hSmooth P A hConnected hregular hdim Γb.toGaga := by
  refine ⟨fun p hp a ps n E h q => ?_, fun p hp a ps n E h q => ?_⟩
  · have hE := Γb.base_divisor p hp a ps n E h
    exact powerTail_coreNorm_of_canonical C hregular hdim σ hSmooth P A hConnected p false n a ps q
      _ (Γb.base_coordinate p hp a ps n E h q) (by
        rw [hE]; simp only [Bool.false_eq_true, if_false, smul_neg]; abel)
  · have hE := Γb.head_divisor p hp a ps n E h
    exact head_coreNorm_of_canonical C hregular hdim σ hSmooth P A hConnected p a ps n q
      _ (Γb.head_coordinate p hp a ps n E h q) (by rw [hE, add_comm])

end Structure

/-! ## The λ-metric bridge with only the refined GAGA citation -/

section OnePlace

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance baseOnePlaceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
attribute [local instance]
  instHasExtSheafOpensCarrierCarrierCommRingCatComplexFibreGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instHasExtSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
  instEnoughInjectivesSheafOpensCarrierCarrierCommRingCatSpecOfComplexGrothendieckTopologyAddCommGrpCat_faltingsRRActualFiniteSignedHorizontalNorm
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (w : InfinitePlace K)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C w.embedding)]

local notation "GA" => complexFibreMultiplicativeGreen C w.embedding hSmooth (P w) (A w) (hConnected w)
local notation "dA" => xSigmaInsertionData C w.embedding hSmooth (GA)
  (ArithCoh.Faltings.Noether.xSigmaGreen_pos' C w.embedding hSmooth (P w) (A w) (hConnected w))
  (ArithCoh.Faltings.Noether.xSigmaGreen_resNorm_pos C w.embedding hSmooth (P w) (A w) (hConnected w))

include hν0Hom hν0Pos in
/-- **The λ-metric bridge under the GAGA citation alone** (follow-up 41). For the Theorem-1 data
`dA` of `X_w` with the fold's Green function `G_A` and a GAGA δ-functor with the canonical
analytification of fibres (`Γb : FaltingsGagaCanonicalBase`: `fibre_natural` + the canonical
coordinate and divisor on the base carriers): the FRR metric of `O(D)` at `w` is
`exp(−D_w · χ_geom(D))` times the Theorem-1 metric of `D ⊗_w ℂ`, for every Theorem-1 system `ν`
normalised at `O` by `ν0 w` (`h0`). Compared with `actualRRGreenLambdaNorm_gaga_scalar_canonical`,
the hypothesis `FaltingsFoldFibreMatchingBase` is now proved (`foldFibreMatchingBase`). -/
theorem actualRRGreenLambdaNorm_gaga_scalar_base (D : (baseLines% actualRRDivisor) C)
    (Γb : letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
      FaltingsGagaCanonicalBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim (dA))
    {νs : (ComplexRationalPoint C w.embedding →₀ ℤ) → ℝ} (hνs : (dA).IsSystem νs)
    (h0 : (Γb.toGaga.gaga (complexLine C w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0
      FoldLine.unit).scalar (ν0 w) = νs 0) :
    (Γb.toGaga.gaga (complexLine C w.embedding ((baseLines% actualRRDivisorSheaf) C hregular hdim D))
        (actualRRDivisorAtPlace C hregular hdim w.embedding D) (foldLine_divisor D)).scalar
      (actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D w) =
      Real.exp (-D.2 w * actualRRGeometricEuler C hregular hdim D) *
        νs (actualRRDivisorAtPlace C hregular hdim w.embedding D) := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C w.embedding hSmooth
  exact actualRRGreenLambdaNorm_gaga_scalar_canonical C hregular hdim hSmooth P A hConnected ν0
    hν0Hom hν0Pos w D Γb.toFaltingsGagaCanonical
    (Γb.foldFibreMatchingBase C w.embedding hSmooth (P w) (A w) (hConnected w) hregular hdim) hνs h0

end OnePlace

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.xSigmaResNorm_eq_regularPart
#print axioms ArithCoh.Faltings.RiemannRochConstruction.cartierRRDerivative_mul_coefficient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.primeNegative_coefficient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.powerTail_coefficient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.powerTail_coreNorm_of_canonical
#print axioms ArithCoh.Faltings.RiemannRochConstruction.head_coreNorm_of_canonical
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaCanonicalBase
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsGagaCanonicalBase.foldFibreMatchingBase
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm_gaga_scalar_base
