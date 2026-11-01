module

public import RequestProject.Jorgenson.ForwardDeligneAnomalyPairing
public import RequestProject.Jorgenson.ForwardDeligneIC2Metric
public import RequestProject.Jorgenson.ForwardDeligneSerreNormalization
public import RequestProject.Jorgenson.ForwardDeligneTheorem11

/-!
# Deligne §11.2: metric independence of `Φ` from the anomaly formulas

Deligne obtains the metric independence of `Φ(X,E,h,g) = log(‖x‖/‖y‖)` from the curvature
identity `d'd''Φ = 0` (11.1.2) and 2.4.4. On a fixed curve the economical route is to compute
how both sides of (11.1.1) change under a change of metric and to show the changes agree.

## The anomaly calculus on a fixed curve (`CurveForms`)

Functions `Fun` (log-squared changes of metric), `(1,1)`-forms `Ω` (curvature forms), the
integration pairing `pair f α = ∫ f α` and `ddc = (1/2πi)d'd''` with Green's symmetry
`∫ f ddc g = ∫ g ddc f`. A *change* on a metrized line is `x = (c, f)`: old curvature
`c = c¹(L, ‖·‖)` and log-squared change `f` (`‖·‖ ↦ ‖·‖ e^f`); the new curvature is
`c + ddc f` (`Change.newC`). Tensor products / duals are sums / negatives of changes.

* `anom x y = ∫ f (c_M + ddc g) + ∫ g c_L` — the change of `log‖⟨ℓ,m⟩‖` for the Deligne
  pairing metric (1.5.1). In the chart model this is a *theorem*
  (`chart_pairing_anomaly`, from `ChartLogNorm.delignePairingLog_metricChange_both`), with
  `chartForms` the chart instance (test functions, `ddc = −(1/4π)Δ`).
* `anom_symm` (compatible with `⟨L,M⟩ ≅ ⟨M,L⟩`), bi-additivity, and the cocycle law
  `anom_cocycle` (two successive changes add up: the anomaly is path-independent).

## Riemann–Roch combination

For a line bundle `L` (with `ω`): `rhsAnomLine ω L = Δ⟨ω,ω⟩ + 6 Δ⟨L, L⊗ω⁻¹⟩` (`IC²(L)` has the
trivial metric, `ic2LogNorm_rankOne`). For an orthogonal sum `E = ⊕ Lᵢ` of rank `r`
(`IC²(E) = ⊗_{i<j}⟨Lᵢ,Lⱼ⟩`, `δ² = 0` for a split metric):
`rhsAnom ω Ls r = r Δ⟨ω,ω⟩ + 6 Δ⟨det E, det E ⊗ ω⁻¹⟩ − 12 ΔIC²(E)`.

* `rhsAnom_split`: `rhsAnom ω Ls r = Σᵢ rhsAnomLine ω Lᵢ` — the RR anomaly of a split bundle
  is the sum of the line-bundle ones (pure bilinear algebra, needs `anom_symm`).
* `bgs_iff_balance`: the Bismut–Gillet–Soulé anomaly of the torsion of a line bundle,
  `12 ΔT = 6∫f(c_L + c_L' − c_ω − ddc φ) + 6∫(f−φ)c_L + ∫φ(2c_ω + ddc φ)`
  (`bgsTwelve`) is *exactly* the balance `12ΔT = rhsAnomLine` (definitional unfolding).
  For `φ = 0` it is the familiar `ΔT = ½∫f(c₁(L)+c₁(L')) − ½∫ f c₁(ω)`
  (`bgsTwelve_fix_omega`), and for `L = O`, `f = 0` it is `12ΔT = Δ⟨ω,ω⟩`, which is what
  `ForwardDeligneAnomalyNoether.noether_anomaly_scalar` proves on `X_σ` from Polyakov.

## Metric independence
* `phi_metric_independent`: if `Φ = 12 logT − rhsLog` and the two logs transform by anomalies
  that balance, `Φ` is the same for all metrics (any two metrics differ by a change: a
  torsor). `phi_split_metric_independent` does this for split bundles from the line-bundle
  balances and additivity of the torsion anomaly.

## Constant changes on the actual `X_σ`
* `constant_rhs_anomaly`: for `ω` fixed and `‖·‖_L ↦ ‖·‖_L · d`, the RR anomaly is
  `12 (deg L + 1 − g) log d`.
* `torsion_constant_balance`: the actual Deligne torsion norm on `det H•(X_σ, L)` changes by
  `12·2Δlog‖·‖ = 12 (h⁰ − h¹) log d` (`deligneTorsionNorm_lineMetricScale`), so the balance
  for constant changes holds **iff** `h⁰ − h¹ = deg L + 1 − g` (Riemann–Roch; a hypothesis,
  RR for the analytic cohomology of `X_σ` is not on the branch).

## `IC²` for a general filtration
* `ic2LogNorm_change`: in the §10 model, `Δ log‖x_F‖² = Σ_{i<j} Δ log‖⟨grᵢ,grⱼ⟩‖ − ∫ Σ Δδ²_k`.

## Connection to `deligne_11_2`
* `deligne_11_2_of_metric_independence`: a `Φ` on metrized classes of degree `d`, rank `r`
  that is metric-independent, additive and Serre-compatible on some choice of metrics is
  `a·r` for **every** metric.
-/

@[expose] public noncomputable section

open Finset MeasureTheory TopologicalSpace
open scoped Distributions

namespace ArithCoh.Jorgenson.DeligneAnomaly

/-- The integration calculus on a fixed compact curve. -/
structure CurveForms (R Fun Ω : Type*) [CommRing R] [AddCommGroup Fun] [AddCommGroup Ω] where
  /-- `∫ f α`. -/
  pair : Fun →+ Ω →+ R
  /-- `(1/2πi) d'd''`. -/
  ddc : Fun →+ Ω
  /-- Green: `∫ f ddc g = ∫ g ddc f`. -/
  pair_ddc_symm : ∀ f g, pair f (ddc g) = pair g (ddc f)

variable {R Fun Ω : Type*} [CommRing R] [AddCommGroup Fun] [AddCommGroup Ω]
  (T : CurveForms R Fun Ω)

namespace CurveForms

/-- New curvature after the change `x = (c, f)`: `c + ddc f`. -/
def newC (x : Ω × Fun) : Ω := x.1 + T.ddc x.2

/-- **Anomaly of the Deligne pairing (1.5.1)**: changing `L` by `f` and `M` by `g` changes
`log‖⟨ℓ,m⟩‖` by `∫ f c¹(M, new) + ∫ g c¹(L, old)`. -/
def anom (x y : Ω × Fun) : R := T.pair x.2 (T.newC y) + T.pair y.2 x.1

theorem anom_symm (x y : Ω × Fun) : T.anom x y = T.anom y x := by
  simp only [anom, newC, map_add]
  rw [T.pair_ddc_symm]; ring

theorem anom_add_left (x x' y : Ω × Fun) : T.anom (x + x') y = T.anom x y + T.anom x' y := by
  simp only [anom, newC, Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]; ring

theorem anom_add_right (x y y' : Ω × Fun) : T.anom x (y + y') = T.anom x y + T.anom x y' := by
  rw [anom_symm, anom_add_left, anom_symm, T.anom_symm y']

theorem anom_neg_right (x y : Ω × Fun) : T.anom x (-y) = -T.anom x y := by
  have h := T.anom_add_right x y (-y)
  rw [add_neg_cancel] at h
  have h0 : T.anom x 0 = 0 := by simp [anom, newC]
  rw [h0] at h; linear_combination -h

theorem anom_sub_right (x y y' : Ω × Fun) : T.anom x (y - y') = T.anom x y - T.anom x y' := by
  rw [sub_eq_add_neg, anom_add_right, anom_neg_right, ← sub_eq_add_neg]

theorem anom_sum_left (s : Finset ℕ) (L : ℕ → Ω × Fun) (y : Ω × Fun) :
    T.anom (∑ i ∈ s, L i) y = ∑ i ∈ s, T.anom (L i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anom, newC]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, anom_add_left, ih]

/-- Change after change: the base of the second change is the new metric. -/
def after (x : Ω × Fun) (f' : Fun) : Ω × Fun := (T.newC x, f')

/-- **Cocycle law.** Two successive changes of the metrics on `L` and `M` give the anomaly
of the composite change: the pairing anomaly is path independent. -/
theorem anom_cocycle (x y : Ω × Fun) (f' g' : Fun) :
    T.anom (x.1, x.2 + f') (y.1, y.2 + g') =
      T.anom x y + T.anom (T.after x f') (T.after y g') := by
  obtain ⟨c, f⟩ := x
  obtain ⟨d, g⟩ := y
  simp only [anom, after, newC, map_add, AddMonoidHom.add_apply]
  rw [T.pair_ddc_symm f g']; ring

/-! ### The Riemann–Roch combination -/

/-- RR anomaly of the right side of (11.1.1) for a line bundle `L`:
`Δ⟨ω,ω⟩ + 6 Δ⟨L, L⊗ω⁻¹⟩ − 12·0`. -/
def rhsAnomLine (ω L : Ω × Fun) : R := T.anom ω ω + 6 * T.anom L (L - ω)

/-- `Σ_{i<j<r} F i j`. -/
def pairSum (r : ℕ) (F : ℕ → ℕ → R) : R := ∑ j ∈ range r, ∑ i ∈ range j, F i j

/-- The anomaly of the `IC²` metric of a split bundle `⊕_{i<r} Lᵢ` with the orthogonal sum
metric: `IC²(E) = ⊗_{i<j}⟨Lᵢ,Lⱼ⟩` with `δ² = 0` (`DeligneIC2.FiltrationData.ic2LogNorm`). -/
def ic2Anom (Ls : ℕ → Ω × Fun) (r : ℕ) : R := pairSum r fun i j => T.anom (Ls i) (Ls j)

/-- RR anomaly of the right side of (11.1.1) for `E = ⊕_{i<r} Lᵢ`:
`r Δ⟨ω,ω⟩ + 6 Δ⟨det E, det E⊗ω⁻¹⟩ − 12 ΔIC²(E)`, `det E = ⊗ Lᵢ`. -/
def rhsAnom (ω : Ω × Fun) (Ls : ℕ → Ω × Fun) (r : ℕ) : R :=
  r * T.anom ω ω + 6 * T.anom (∑ i ∈ range r, Ls i) ((∑ i ∈ range r, Ls i) - ω) -
    12 * T.ic2Anom Ls r

/-- **The RR anomaly of a split bundle is the sum of the line-bundle RR anomalies.** -/
theorem rhsAnom_split (ω : Ω × Fun) (Ls : ℕ → Ω × Fun) (r : ℕ) :
    T.rhsAnom ω Ls r = ∑ i ∈ range r, T.rhsAnomLine ω (Ls i) := by
  induction r with
  | zero => simp [rhsAnom, ic2Anom, pairSum, anom, newC]
  | succ r ih =>
    rw [sum_range_succ, ← ih]
    simp only [rhsAnom, rhsAnomLine, ic2Anom, pairSum, sum_range_succ]
    set S := ∑ i ∈ range r, Ls i
    have h1 : T.anom (S + Ls r) (S + Ls r - ω) =
        T.anom S (S - ω) + 2 * T.anom S (Ls r) + T.anom (Ls r) (Ls r - ω) := by
      rw [show S + Ls r - ω = (S - ω) + Ls r by abel, anom_add_left, anom_add_right,
        anom_add_right, T.anom_sub_right (Ls r) S ω, T.anom_sub_right (Ls r) (Ls r) ω,
        T.anom_symm (Ls r) S]
      ring
    have h2 : ∑ i ∈ range r, T.anom (Ls i) (Ls r) = T.anom S (Ls r) := (T.anom_sum_left _ _ _).symm
    rw [h1, h2]
    push_cast
    ring

/-! ### The torsion side: Bismut–Gillet–Soulé form of the anomaly -/

/-- Twelve times the BGS anomaly of the torsion metric on `det RΓ(X, L)` under
`‖·‖_L ↦ ‖·‖_L e^f`, `‖·‖_ω ↦ ‖·‖_ω e^φ` (log squared lengths). -/
def bgsTwelve (ω L : Ω × Fun) : R :=
  6 * (T.pair L.2 (T.newC L - ω.1 - T.ddc ω.2) + T.pair (L.2 - ω.2) L.1) +
    T.pair ω.2 (ω.1 + T.newC ω)

/-- The BGS form of the torsion anomaly is exactly the RR balance. -/
theorem bgsTwelve_eq_rhsAnomLine (ω L : Ω × Fun) : T.bgsTwelve ω L = T.rhsAnomLine ω L := by
  obtain ⟨c, φ⟩ := ω
  obtain ⟨cL, f⟩ := L
  simp only [bgsTwelve, rhsAnomLine, anom, newC, Prod.fst_sub, Prod.snd_sub, map_sub, map_add,
    AddMonoidHom.sub_apply]
  ring

theorem bgs_iff_balance (ω L : Ω × Fun) (ΔT : R) :
    12 * ΔT = T.bgsTwelve ω L ↔ 12 * ΔT = T.rhsAnomLine ω L := by
  rw [bgsTwelve_eq_rhsAnomLine]

/-- With `ω` fixed: `12ΔT = 6 ∫ f (c₁(L) + c₁(L, new) − c₁(ω))`, i.e.
`ΔT = ½∫ f (c₁(L)+c₁(L')) − ½ ∫ f c₁(ω)`. -/
theorem bgsTwelve_fix_omega (cω : Ω) (L : Ω × Fun) :
    T.bgsTwelve (cω, 0) L = 6 * T.pair L.2 (L.1 + T.newC L - cω) := by
  simp only [bgsTwelve, newC, map_add, map_sub, map_zero, sub_zero, add_zero,
    AddMonoidHom.zero_apply]
  ring

/-- For `L = O` with its trivial metric fixed: `12 ΔT = Δ⟨ω,ω⟩`
(the content of `noether_anomaly_scalar` on `X_σ`). -/
theorem bgsTwelve_trivial_line (ω : Ω × Fun) : T.bgsTwelve ω 0 = T.anom ω ω := by
  simp [bgsTwelve, anom, newC]
  ring

end CurveForms

/-! ### Metric independence -/

/-- **Metric independence from balanced anomalies.** Metrics form a torsor under changes `G`;
`Φ = 12 logT − rhsLog`, each log transforming by its anomaly. If the anomalies balance,
`Φ` does not depend on the metric. -/
theorem phi_metric_independent {G M : Type*} [AddGroup G] [AddTorsor G M]
    (logT rhsLog : M → ℝ) (ΔT ΔR : G → M → ℝ)
    (hT : ∀ c m, logT (c +ᵥ m) = logT m + ΔT c m)
    (hR : ∀ c m, rhsLog (c +ᵥ m) = rhsLog m + ΔR c m)
    (balance : ∀ c m, 12 * ΔT c m = ΔR c m) (m m' : M) :
    12 * logT m - rhsLog m = 12 * logT m' - rhsLog m' := by
  have h := vsub_vadd m m'
  rw [← h, hT, hR, ← balance]; ring

/-- **Split bundles.** If the torsion anomaly is additive over the summands of
`E = ⊕_{i<r} Lᵢ` and each line bundle satisfies the BGS balance, then the anomalies of the
two sides of (11.1.1) for `E` agree. -/
theorem split_balance (T : CurveForms ℝ Fun Ω) (ω : Ω × Fun) (Ls : ℕ → Ω × Fun) (r : ℕ)
    (ΔT : ℕ → ℝ) (ΔTE : ℝ) (additive : ΔTE = ∑ i ∈ range r, ΔT i)
    (bgs : ∀ i < r, 12 * ΔT i = T.bgsTwelve ω (Ls i)) :
    12 * ΔTE = T.rhsAnom ω Ls r := by
  rw [T.rhsAnom_split, additive, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [bgs i (mem_range.mp hi), T.bgsTwelve_eq_rhsAnomLine]

/-! ### The chart model is an instance, and its pairing anomaly is `anom` -/

section Chart

open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneSerre

variable {U : Opens ℂ}

theorem integrable_test_mul (f g : 𝓓(U, ℂ)) : Integrable (fun z => f z * g z) :=
  (f.contDiff.continuous.mul g.contDiff.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- `∫ f α` on test functions. -/
def chartPair : 𝓓(U, ℂ) →+ 𝓓(U, ℂ) →+ ℂ where
  toFun f :=
    { toFun := fun α => ∫ z, f z * α z
      map_zero' := by simp
      map_add' := fun α β => by
        simp only [TestFunction.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_test_mul f α) (integrable_test_mul f β) }
  map_zero' := by ext α; simp
  map_add' f g := by
    ext α
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      TestFunction.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_test_mul f α) (integrable_test_mul g α)

/-- `ddc = (1/2πi)d'd'' = −(1/4π) Δ` on test functions (`deligne_ddc_constant`). -/
def chartDdc : 𝓓(U, ℂ) →+ 𝓓(U, ℂ) :=
  ((-(1 / (4 * (Real.pi : ℂ)))) • chartLaplacian U).toLinearMap.toAddMonoidHom

theorem chartDdc_apply (f : 𝓓(U, ℂ)) (z : ℂ) :
    chartDdc f z = -(1 / (4 * (Real.pi : ℂ))) * chartLaplacian U f z := rfl

/-- The chart model (P¹ affine chart, test functions) as an anomaly calculus. -/
def chartForms (U : Opens ℂ) : CurveForms ℂ 𝓓(U, ℂ) 𝓓(U, ℂ) where
  pair := chartPair
  ddc := chartDdc
  pair_ddc_symm f g := by
    change (∫ z, f z * chartDdc g z) = ∫ z, g z * chartDdc f z
    simp only [chartDdc_apply]
    have e1 : (fun z => f z * (-(1 / (4 * (Real.pi : ℂ))) * chartLaplacian U g z)) =
        fun z => -(1 / (4 * (Real.pi : ℂ))) * (chartLaplacian U g z * f z) := by
      funext z; ring
    have e2 : (fun z => g z * (-(1 / (4 * (Real.pi : ℂ))) * chartLaplacian U f z)) =
        fun z => -(1 / (4 * (Real.pi : ℂ))) * (g z * chartLaplacian U f z) := by
      funext z; ring
    rw [e1, e2, integral_const_mul, integral_const_mul,
      ChartLogNorm.integral_chartLaplacian_mul_symm]

/-- The curvature `c¹(u) = −(1/4π)Δφᵤ` of a chart log-norm datum, as a test function. -/
def chartC1 (u : ChartLogNorm U) : 𝓓(U, ℂ) := chartDdc u.φ

theorem chartC1_apply (u : ChartLogNorm U) (z : ℂ) :
    chartC1 u z = ChartLogNorm.c1Density u z := rfl

/-- **The chart pairing anomaly is `anom`.** For `‖·‖_L ↦ ‖·‖_L e^{κ+f}` and
`‖·‖_M ↦ ‖·‖_M e^{κ'+g}`, `Δ log‖⟨ℓ,m⟩‖ = anom (c¹(L), f) (c¹(M), g)`. -/
theorem chart_pairing_anomaly (hPL : LogPointCharge U) (κ κ' : ℂ) (f g : 𝓓(U, ℂ))
    (u v : ChartLogNorm U) :
    ChartLogNorm.delignePairingLog (ChartLogNorm.metricChange κ f + u)
        (ChartLogNorm.metricChange κ' g + v) - ChartLogNorm.delignePairingLog u v =
      (chartForms U).anom (chartC1 u, f) (chartC1 v, g) := by
  rw [ChartLogNorm.delignePairingLog_metricChange_both hPL]
  have hnew : ∀ z, CurveForms.newC (chartForms U) (chartC1 v, g) z =
      ChartLogNorm.c1Density (ChartLogNorm.metricChange κ' g + v) z := by
    intro z
    rw [ChartLogNorm.c1Density_metricChange_add]
    change chartC1 v z + chartDdc g z = _
    rw [chartC1_apply, add_comm]; rfl
  change _ = (∫ z, f z * CurveForms.newC (chartForms U) (chartC1 v, g) z) +
    ∫ z, g z * chartC1 u z
  simp only [hnew, chartC1_apply]
  ring

end Chart

/-! ### Constant changes on the actual `X_σ` -/

/-- Integration calculus with constants: `∫ c · α = c · deg α`, `ddc c = 0`. -/
structure CurveFormsConst (Fun Ω : Type*) [AddCommGroup Fun] [AddCommGroup Ω]
    extends CurveForms ℝ Fun Ω where
  deg : Ω →+ ℝ
  const : ℝ → Fun
  pair_const : ∀ c α, pair (const c) α = c * deg α
  ddc_const : ∀ c, ddc (const c) = 0

/-- **RR anomaly for a constant change** `‖·‖_L ↦ ‖·‖_L e^a` (`ω` fixed):
`12 a (deg L + 1 − g)`, where `deg c¹(L) = deg L`, `deg c¹(ω) = 2g − 2`. -/
theorem constant_rhs_anomaly (T : CurveFormsConst Fun Ω) (cω cL : Ω) (g degL a : ℝ)
    (hω : T.deg cω = 2 * g - 2) (hL : T.deg cL = degL) :
    T.toCurveForms.rhsAnomLine (cω, 0) (cL, T.const a) = 12 * a * (degL + 1 - g) := by
  simp only [CurveForms.rhsAnomLine, CurveForms.anom, CurveForms.newC, Prod.fst_sub,
    Prod.snd_sub, map_zero, AddMonoidHom.zero_apply, sub_zero, add_zero, T.ddc_const,
    T.pair_const, map_sub, hω, hL]
  ring

section Actual

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance anomalyBalancePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- **Constant changes: torsion anomaly on `X_σ` vs RR anomaly.** For `H ↦ dH` (the
log squared length of every section of `L` moves by `a = log d`, `ω` fixed), the actual
Deligne torsion norm on `det H•(X_σ, L)` satisfies
`12 · 2 Δ log‖t‖_{a.t.} = 12 (h⁰ − h¹) log d`, and this equals the RR anomaly
`rhsAnomLine (c¹(ω), 0) (c¹(L), log d) = 12 log d (deg L + 1 − g)` as soon as
`h⁰ − h¹ = deg L + 1 − g` (Riemann–Roch, hypothesis `hRR`). -/
theorem torsion_constant_balance (d : ℝ) (hd : 0 < d)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    (T : CurveFormsConst Fun Ω) (cω cL : Ω) (g degL : ℝ)
    (hω : T.deg cω = 2 * g - 2) (hL : T.deg cL = degL)
    (hRR : (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) : ℝ) -
      Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H) = degL + 1 - g) :
    12 * (2 * (Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A
          (complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd)
          (complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
            C σ hSmooth L P A H d hd t)) -
        Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t))) =
      T.toCurveForms.rhsAnomLine (cω, 0) (cL, T.const (Real.log d)) := by
  rw [constant_rhs_anomaly T cω cL g degL _ hω hL,
    DeligneSerre.log_deligneTorsionNorm_lineMetricScale C σ hSmooth L P A H d hd ht, ← hRR]
  ring

/-- Conversely, the constant-change balance forces Riemann–Roch for the analytic Euler
characteristic (for any `d ≠ 1`): the anomaly route to metric independence *contains* RR. -/
theorem riemannRoch_of_torsion_constant_balance (d : ℝ) (hd : 0 < d) (hd1 : d ≠ 1)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    (T : CurveFormsConst Fun Ω) (cω cL : Ω) (g degL : ℝ)
    (hω : T.deg cω = 2 * g - 2) (hL : T.deg cL = degL)
    (balance : 12 * (2 * (Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A
          (complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd)
          (complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
            C σ hSmooth L P A H d hd t)) -
        Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t))) =
      T.toCurveForms.rhsAnomLine (cω, 0) (cL, T.const (Real.log d))) :
    (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) : ℝ) -
      Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H) = degL + 1 - g := by
  rw [constant_rhs_anomaly T cω cL g degL _ hω hL,
    DeligneSerre.log_deligneTorsionNorm_lineMetricScale C σ hSmooth L P A H d hd ht] at balance
  have hlog : Real.log d ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact hd.ne' h
    · exact hd1 h
    · linarith
  have : (12 * Real.log d) * (((Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) : ℝ) -
      Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)) - (degL + 1 - g)) = 0 := by
    linear_combination balance
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero (by norm_num) hlog)
  · linarith

end Actual

/-! ### The `IC²` anomaly for a general filtration (§10 model) -/

open DeligneIC2 in
/-- **Change of the `IC²` metric `g^F` (10.3) under a change of the metric on `E`.** For two
metrics on the same filtered bundle (any family `X → S`, `FamilyForms`), the log squared
length of the generator changes by the pairing anomalies of the graded pieces minus the
fibre integral of the change of the Bott–Chern forms:
`Δ log‖x_F‖² = Σ_{i<j} Δ log‖⟨grᵢ, grⱼ⟩‖ − ∫_{X/S} Σ_k Δδ²_k`. For a split metric
(`δ² = 0` before and after) only the pairing anomalies remain (`ic2Anom`). -/
theorem ic2LogNorm_change {Fun' Ω11S Ω11 Ω22 : Type*} [AddCommGroup Fun'] [AddCommGroup Ω11S]
    [AddCommGroup Ω11] [AddCommGroup Ω22] {T : FamilyForms Fun' Ω11S Ω11 Ω22} {r : ℕ}
    (E E' : FiltrationData T r) (k : ℕ) :
    E'.ic2LogNorm k - E.ic2LogNorm k =
      FiltrationData.pairSum k (fun i j => E'.pairLog i j - E.pairLog i j) -
        T.int11 (∑ l ∈ range k, (E'.delta2 l - E.delta2 l)) := by
  simp only [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_sub_distrib, map_sub]
  abel

/-! ### Connection to `deligne_11_2` -/

/-- **§11.2 with metric independence as a proved step.** Let `Met d r` be the metrized
classes of degree `d` and rank `r` and `Φ` Deligne's invariant on them. If `Φ` is metric
independent (e.g. by `phi_metric_independent` from balanced anomalies), and additivity
(11.1.3) and Serre duality (11.1.4) hold for one choice of metrics `ref`, then
`Φ = a · rk` for **every** metric. -/
theorem deligne_11_2_of_metric_independence (g : ℕ) {Met : ℤ → ℤ → Type*}
    (Φ : ∀ d r, Met d r → ℝ) (ref : ∀ d r, Met d r)
    (indep : ∀ d r (m m' : Met d r), Φ d r m = Φ d r m')
    (additive : ∀ d r d' r', Φ (d + d') (r + r') (ref _ _) =
      Φ d r (ref d r) + Φ d' r' (ref d' r'))
    (serre : ∀ d, Φ d 1 (ref d 1) = Φ (2 * g - 2 - d) 1 (ref _ 1)) :
    ∃ a : ℝ, ∀ d r (m : Met d r), Φ d r m = a * r := by
  obtain ⟨a, ha⟩ := Deligne11.deligne_11_2 g (fun d r => Φ d r (ref d r)) additive serre
  exact ⟨a, fun d r m => by rw [indep d r m (ref d r)]; exact ha d r⟩

end ArithCoh.Jorgenson.DeligneAnomaly
