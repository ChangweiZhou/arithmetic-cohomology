import FaltingsIfaceAdmissible
import FaltingsArakelovAdmissibleOmegaCalculus
import RequestProject.Archimedean.ComplexFibreArakelovAreaDensity
import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives

/-! # M4 (G05), part 1: the named Props and the residue log-norm in a chart

Faltings p. 393–394: the residue metric `‖dz‖(P) = lim_{Q→P} |z(Q) - z(P)| / G(P,Q)` on `ω` is
admissible for `μ_Ar`, i.e. `c₁(ω̂_res) = (2g-2) μ_Ar`. The classical route (Arakelov):
1. Hodge decomposition of the L² one-forms;
2. `∂_z ∂̄_w log G(z,w)` through the Bergman kernel `Σ ω_j(z) conj ω_j(w)`;
3. diagonal regularization of `log G` at `z = w`;
4. the curvature of `‖dz‖` is `(2g-2) μ_Ar`.

## Named Props (NOT proved; each is used as a hypothesis, listed in every docstring)

* `ArakelovGreenDiagonalRegularization` (step 3, research-scale): in the canonical chart `z_x` at
  every point `x`, `log G(z, w) = log |w - z| + H(z, w)` with `H` real-smooth on `N × N`. This is
  the smooth form of `ArakelovGreenJointRegularity` (rr/FaltingsArakelovVolumeKernelFamily.lean,
  continuity only), whose open part is recorded in rr/FaltingsArakelovVolumeJointRegularity.lean.
* `ArakelovGreenBergmanIdentity` (steps 1–2, research-scale): for every such `H` and every
  L²-orthonormal basis `(ω_a)` of the holomorphic one-forms, `∂_z ∂̄_w H = (π/2) Σ_a ω_a(z) conj ω_a(w)`
  (coefficients in the same chart). The constant is fixed by the flat torus: `ℂ/Λ` of area one,
  `ω = dz`, `H(z,w) = k(w-z)`, `Δk = -2π`, so `∂_z∂̄_w H = -Δk/4 = π/2`.
* `ArakelovOmegaFrameChartCompatible` (infrastructure, not research-scale): the coordinate of the
  Kähler frame `dz_c` at `q` in the frame `dz_q`, times `dz_q/dz_x = (z_q ∘ z_x⁻¹)'`, is a
  holomorphic nonvanishing function of `z_x` near `x`. In words: `dz_c` is a holomorphic frame and
  the point coordinate at `q` is the chart derivative. The tree proves this only on principal
  affine overlaps in affine Kähler form (`complexFibreGlobalTransition_exists_cotangentSheafFrames`),
  not for the point coordinates `actualPointCoordinates` used by d2.
  Obstacle note (what a proof needs): (i) `a_c(q)` is the point value at `q` of the line
  transition `λ_{c,q}` between `cotangentFrame q` and `cotangentFrame c` (via
  `geometricComplexPointSection_smul`, `_restrict`, `actualPointCoordinates_generator`);
  (ii) `λ` on an affine principal overlap is the basis coefficient
  (`coordinateDifferentialBasis_transition`); (iii) its point value is `sectionEvaluation r` of the
  affine Kähler coordinate, `= (z_c ∘ z_q⁻¹)'` when `q` lies in the source of `z_c`
  (`complexFibreGlobalTransition_exists_cotangentSheafFrames`, `principalChart_point_eq`);
  (iv) since the frame domain of `c` need not lie in the source of `z_c`, factor through the frame
  at `x` and prove that `q ↦ λ_{c,x}(q)` is holomorphic in `z_x`
  (`complexFibrePrincipalChartEvaluationAlgHom_analytic` on principal charts).
* `ArakelovOmegaGenusComparison`: `dim_K H¹(X_K, O) = dim_ℂ H⁰(X_σ, Ω¹)` (GAGA + Serre duality +
  flat base change). d2's `OmegaAdmissible` uses the algebraic genus, μ_Ar the analytic one.

## Proved here

* `arakelovOmegaResidueMetric_frameLogNorm`: `log ‖dz_c‖(q) = log (|a_c(q)| e^{Re R_q(q)})`.
* `arakelovOmegaRegularPart_exp_eq`: in the chart `z_x`, `e^{Re R_q(q)} = |(z_q ∘ z_x⁻¹)'| e^{-H(η,η)}`
  at `η = z_x(q)` (uniqueness of the residue limit; this is the diagonal regularization of step 3).
* `arakelovOmegaResidueMetric_frameLogNorm_chart`: near `z_x(x)`,
  `log ‖dz_c‖ ∘ z_x⁻¹ = log |b| - H(η, η)` with `b` holomorphic and nonvanishing.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaResPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaResPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The coordinate `a_c(q)` of `dz_c(q)` in the frame `dz_q` at `q`. -/
def arakelovOmegaFrameCoefficient (c q : Pt)
    (h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) : ℂ :=
  arakelovOmegaPointCoordinate C σ hSmooth q (arakelovOmegaFrameDifferential C σ hSmooth c q h)

/-- **Named Prop (NOT proved; infrastructure).** Frame–chart compatibility: for `x` in the frame
domain of `c`, there is `b` holomorphic and nonvanishing at `z_x(x)` such that near `x`,
`a_c(q) · (z_q ∘ z_x⁻¹)'(z_x(q)) = b(z_x(q))`, i.e. `dz_c = b(z_x) dz_x`. -/
def ArakelovOmegaFrameChartCompatible : Prop :=
  ∀ (c x : Pt), x.val default ∈ cotangentFrameDom C₀ σ hSmooth c →
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (arakelovOmegaChart C σ hSmooth x x) ∧
      b (arakelovOmegaChart C σ hSmooth x x) ≠ 0 ∧
      ∀ᶠ q in 𝓝 x, ∀ h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c,
        arakelovOmegaFrameCoefficient C σ hSmooth c q h *
            deriv (fun w => arakelovOmegaChart C σ hSmooth q ((arakelovOmegaChart C σ hSmooth x).symm w))
              (arakelovOmegaChart C σ hSmooth x q) =
          b (arakelovOmegaChart C σ hSmooth x q)

/-- **Named Prop (NOT proved): the genus comparison** `dim_K H¹(X_K, O) = dim_ℂ H⁰(X_σ, Ω¹)`. -/
def ArakelovOmegaGenusComparison : Prop :=
  ArakelovOmegaMetric.genus C = complexFibreAnalyticGenus C₀ σ hSmooth

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected

/-- The data of a diagonal regularization of `log G` in the canonical chart at `x`:
`N ∋ z_x(x)` open in the chart target, `H` real-smooth on `N × N`, and
`log G(z_x⁻¹ z, z_x⁻¹ w) = log |w - z| + H(z, w)` for `z ≠ w` in `N`. -/
def ArakelovGreenRegularPartOn (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ) : Prop :=
  IsOpen N ∧ N ⊆ (arakelovOmegaChart C σ hSmooth x).target ∧
    ContDiffOn ℝ ∞ H (N ×ˢ N) ∧
    ∀ z ∈ N, ∀ w ∈ N, z ≠ w →
      Real.log (GA ((arakelovOmegaChart C σ hSmooth x).symm z)
        ((arakelovOmegaChart C σ hSmooth x).symm w)) = Real.log ‖w - z‖ + H (z, w)

/-- **Named Prop (NOT proved; step 3, research-scale): diagonal regularization.** At every point
`x`, `log G` is `log |w - z|` plus a jointly real-smooth function in the canonical chart at `x`. -/
def ArakelovGreenDiagonalRegularization : Prop :=
  ∀ x : Pt, ∃ N : Set ℂ, ∃ H : ℂ × ℂ → ℝ, arakelovOmegaChart C σ hSmooth x x ∈ N ∧
    ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H

/-- **Named Prop (NOT proved; steps 1–2, research-scale): the Bergman identity.** For every
diagonal regularization `H` in the chart at `x` and every L²-orthonormal basis `(ω_a)` of the
holomorphic one-forms, `∂_z ∂̄_w H(z, w) = (π/2) Σ_a ω_a(z) conj ω_a(w)` on `N × N`. -/
def ArakelovGreenBergmanIdentity : Prop :=
  ∀ (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ),
    ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H →
    ∀ {ι : Type} [Fintype ι]
      (b : OrthonormalBasis ι ℂ (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)),
    ∀ z ∈ N, ∀ w ∈ N,
      arakelovMixedWirtinger (fun p => (H p : ℂ)) (z, w) =
        ((Real.pi / 2 : ℝ) : ℂ) * ∑ a, (b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) z *
          star ((b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) w)

/-! ### The residue log-norm -/

/-- `log ‖dz_c‖(q) = log (|a_c(q)| · e^{Re R_q(q)})` for the residue metric. -/
theorem arakelovOmegaResidueMetric_frameLogNorm (c q : Pt)
    (h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P A hConnected).frameLogNorm
        C σ hSmooth P A hConnected c q =
      Real.log (‖arakelovOmegaFrameCoefficient C σ hSmooth c q h‖ *
        Real.exp (((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q).val q).re)) := by
  unfold ArakelovOmegaMetric.frameLogNorm
  rw [dif_pos h]
  change Real.log (arakelovOmegaResidueNorm C σ hSmooth P A hConnected q _) = _
  rw [arakelovOmegaResidueNorm_apply]
  rfl

/-- `z_x⁻¹` maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem arakelovOmegaChart_symm_tendsto_nhdsNE (x : Pt) {η : ℂ}
    (hη : η ∈ (arakelovOmegaChart C σ hSmooth x).target) :
    Tendsto (arakelovOmegaChart C σ hSmooth x).symm (𝓝[≠] η)
      (𝓝[≠] ((arakelovOmegaChart C σ hSmooth x).symm η)) := by
  let φ := arakelovOmegaChart C σ hSmooth x
  refine tendsto_nhdsWithin_iff.mpr ⟨((φ.continuousAt_symm hη).tendsto).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds hη), self_mem_nhdsWithin]
    with w hw hwη
  intro heq
  exact hwη (φ.symm.injOn hw hη heq)

/-- **Diagonal value of the regular part.** In the chart at `x`, at `η = z_x(q)`,
`e^{Re R_q(q)} = |(z_q ∘ z_x⁻¹)'(η)| · e^{-H(η,η)}`. -/
theorem arakelovOmegaRegularPart_exp_eq (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ)
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {η : ℂ} (hη : η ∈ N) :
    Real.exp (((complexFibreLogRegularPart C₀ σ hSmooth P A hConnected
        ((arakelovOmegaChart C σ hSmooth x).symm η)).val
          ((arakelovOmegaChart C σ hSmooth x).symm η)).re) =
      ‖deriv (fun w => arakelovOmegaChart C σ hSmooth ((arakelovOmegaChart C σ hSmooth x).symm η)
          ((arakelovOmegaChart C σ hSmooth x).symm w)) η‖ * Real.exp (-H (η, η)) := by
  obtain ⟨hNo, hNt, hH, hrel⟩ := hR
  let φ := arakelovOmegaChart C σ hSmooth x
  set q := φ.symm η with hqdef
  let ψ := arakelovOmegaChart C σ hSmooth q
  let T := φ.symm.trans ψ
  have hηt : η ∈ φ.target := hNt hη
  have hqψ : q ∈ ψ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ q)
  have hηT : η ∈ T.source := ⟨hηt, hqψ⟩
  have hTd : DifferentiableAt ℂ T η :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C₀ σ x)
      (complexFibreCanonicalUnitFrameChart C₀ σ q)).1 η hηT).differentiableAt
  have hT : (fun w => ψ (φ.symm w)) = (T : ℂ → ℂ) := rfl
  change Real.exp _ = ‖deriv (fun w => ψ (φ.symm w)) η‖ * _
  rw [hT]
  -- the residue limit at `q`, pulled back to `η`
  have h1 := (arakelovOmegaResidue_tendsto C σ hSmooth P A hConnected q).comp
    (arakelovOmegaChart_symm_tendsto_nhdsNE C σ hSmooth x hηt)
  -- the same quotient through the regularization
  have hslope : Tendsto (fun w => ‖T w - T η‖ / ‖w - η‖) (𝓝[≠] η) (𝓝 ‖deriv T η‖) := by
    have hs : Tendsto (fun w => (T w - T η) / (w - η)) (𝓝[≠] η) (𝓝 (deriv T η)) := by
      simpa only [slope_fun_def_field] using hTd.hasDerivAt.tendsto_slope
    simpa only [norm_div] using hs.norm
  have hHc : Tendsto (fun w => H (η, w)) (𝓝[≠] η) (𝓝 (H (η, η))) := by
    have hca : ContinuousAt H (η, η) :=
      hH.continuousOn.continuousAt (prod_mem_nhds (hNo.mem_nhds hη) (hNo.mem_nhds hη))
    have hpair : Tendsto (fun w : ℂ => ((η, w) : ℂ × ℂ)) (𝓝 η) (𝓝 (η, η)) :=
      (continuous_const.prodMk continuous_id).tendsto η
    exact (hca.tendsto.comp hpair).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w => ‖T w - T η‖ / ‖w - η‖ / Real.exp (H (η, w))) (𝓝[≠] η)
      (𝓝 (‖deriv T η‖ / Real.exp (H (η, η)))) :=
    hslope.div ((Real.continuous_exp.tendsto _).comp hHc) (Real.exp_pos _).ne'
  have heq : (fun w => ‖T w - T η‖ / ‖w - η‖ / Real.exp (H (η, w))) =ᶠ[𝓝[≠] η]
      ((fun q' => ‖ψ q' - ψ q‖ / GA q q') ∘ φ.symm) := by
    filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hη), self_mem_nhdsWithin] with w hw hwη
    have hwη' : η ≠ w := fun h => hwη h.symm
    have hne : φ.symm w ≠ q := fun h => hwη (φ.symm.injOn (hNt hw) hηt h)
    have hpos : 0 < GA q (φ.symm w) := by
      rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ hne]
      exact Real.exp_pos _
    have hG : GA q (φ.symm w) = ‖w - η‖ * Real.exp (H (η, w)) := by
      rw [← Real.exp_log hpos, hrel η hη w hw hwη', Real.exp_add,
        Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwη))]
    change _ = ‖ψ (φ.symm w) - ψ q‖ / GA q (φ.symm w)
    rw [hG, div_div]
    rfl
  have h3 := h2.congr' heq
  have hu := tendsto_nhds_unique h1 h3
  rw [hu, div_eq_mul_inv, ← Real.exp_neg]

/-- **The residue log-norm in the chart at `x`** (conditional on the named Prop
`ArakelovOmegaFrameChartCompatible` and on diagonal-regularization data at `x`): near `z_x(x)`,
`log ‖dz_c‖ ∘ z_x⁻¹ = log |b| - H(η, η)` with `b` holomorphic and nonvanishing. -/
theorem arakelovOmegaResidueMetric_frameLogNorm_chart
    (hB : ArakelovOmegaFrameChartCompatible C σ hSmooth) (c x : Pt)
    (hx : x.val default ∈ cotangentFrameDom C₀ σ hSmooth c) (N : Set ℂ) (H : ℂ × ℂ → ℝ)
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    (hxN : arakelovOmegaChart C σ hSmooth x x ∈ N) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (arakelovOmegaChart C σ hSmooth x x) ∧
      b (arakelovOmegaChart C σ hSmooth x x) ≠ 0 ∧
      ∀ᶠ η in 𝓝 (arakelovOmegaChart C σ hSmooth x x),
        (ArakelovOmegaMetric.residueMetric C σ hSmooth P A hConnected).frameLogNorm
            C σ hSmooth P A hConnected c ((arakelovOmegaChart C σ hSmooth x).symm η) =
          Real.log ‖b η‖ - H (η, η) := by
  obtain ⟨b, hba, hb0, hev⟩ := hB c x hx
  refine ⟨b, hba, hb0, ?_⟩
  let φ := arakelovOmegaChart C σ hSmooth x
  have hxs : x ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ x)
  have hz0 : φ.symm (φ x) = x := φ.left_inv hxs
  have hct : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have h := (φ.continuousAt_symm (φ.map_source hxs)).tendsto
    rwa [hz0] at h
  have hU : ∀ᶠ q in 𝓝 x, q.val default ∈ cotangentFrameDom C₀ σ hSmooth c :=
    (complexRationalPoint_isOpen_preimage_open C₀ σ (cotangentFrameDom C₀ σ hSmooth c)).mem_nhds hx
  have hbne : ∀ᶠ η in 𝓝 (φ x), b η ≠ 0 := hba.continuousAt.eventually_ne hb0
  have hN : ∀ᶠ η in 𝓝 (φ x), η ∈ N := hR.1.mem_nhds hxN
  filter_upwards [hct.eventually hev, hct.eventually hU, hbne, hN] with η h1 h2 h3 h4
  have hqη : φ (φ.symm η) = η := φ.right_inv (hR.2.1 h4)
  rw [arakelovOmegaResidueMetric_frameLogNorm C σ hSmooth P A hConnected c _ h2,
    arakelovOmegaRegularPart_exp_eq C σ hSmooth P A hConnected x N H hR h4]
  have hb := h1 h2
  change _ * deriv _ (φ (φ.symm η)) = b (φ (φ.symm η)) at hb
  rw [hqη] at hb
  rw [← mul_assoc, ← norm_mul, hb, Real.log_mul (norm_ne_zero_iff.mpr h3) (Real.exp_pos _).ne',
    Real.log_exp]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
