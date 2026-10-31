module

public import RequestProject.Faltings.Elliptic.FibreTorusMeasure
public import RequestProject.Faltings.Elliptic.TorusGreenUnique
public import RequestProject.Archimedean.ChartRealLaplacian

/-!
# The fibre Green function in torus coordinates (E03 identification, from uniformization data)

For uniformization data `U` (`FaltingsEllipticFibreUniformization`) of an elliptic fibre and a pole
`q = coord z`, the pullback `H(v) = log G(q, coord(z + v))` of the M14 Green function satisfies
* `greenReg`: `C²` with `ΔH = -2π/b` off the lattice — item 3 (the chart equation
  `Δ_eucl(Π ∘ φ_i⁻¹) = 2πA_i/V`), the holomorphic chain rule (item 4), flatness
  `A_i |T'|² = c`, and `V = c·b` (item 6);
* `greenSing`: `H(v) = log|v| + k(v)` near `0` with `k` of class `C²` (the chart factorization
  `G(q, φ⁻¹w) = |w - a| e^{-Re reg}` and `T(v) - a = v · dslope T 0 v`);
* `greenMean`: `∫_{(0,1]²} H(s + tτ) = 0` (`∫ Π dμ_A = 0` and item 6);
hence `G(coord z, coord w) = exp g_τ(z - w)` (`green_eq`) by `faltingsEllipticTorusGreen_eq_of_isGreen`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open InnerProductSpace Laplacian
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance fibreTorusGreenTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance fibreTorusGreenMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance fibreTorusGreenBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance fibreTorusGreenT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

namespace FaltingsEllipticFibreUniformization

variable {A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
  (U : FaltingsEllipticFibreUniformization C σ hSmooth A)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The pulled-back logarithmic Green function `H_z(v) = log G(coord z, coord(z + v))`. -/
def logGreen (z v : ℂ) : ℝ :=
  Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (U.coord z)
    (U.coord (z + v)))

/-- The chart map `T(v) = φ_i(coord(z + v))`. -/
def chartMap (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ) : ℂ → ℂ :=
  fun v => complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
    (U.coord (z + v))

theorem chartMap_analyticAt
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z v : ℂ)
    (hv : U.coord (z + v) ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    AnalyticAt ℂ (U.chartMap i z) v :=
  (U.chart_analytic i (z + v) hv).comp (analyticAt_const.add analyticAt_id)

theorem chartMap_deriv
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z v : ℂ)
    (hv : U.coord (z + v) ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    deriv (U.chartMap i z) v = deriv (fun w => complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i (U.coord w)) (z + v) := by
  have h := ((U.chart_analytic i (z + v) hv).differentiableAt.hasDerivAt).comp_const_add z v
  exact h.deriv

theorem chartMap_flat
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z v : ℂ)
    (hv : U.coord (z + v) ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    A.weight i (U.chartMap i z v) * ‖deriv (U.chartMap i z) v‖ ^ 2 = U.density := by
  rw [U.chartMap_deriv i z v hv]
  exact U.flat i (z + v) hv

theorem coord_ne_of_offLattice {z v : ℂ} (hv : ∀ j k : ℤ, v ≠ j + k * U.τ) :
    U.coord (z + v) ≠ U.coord z := fun h => by
  obtain ⟨j, k, hjk⟩ := (U.coord_eq_iff _ _).1 h
  exact hv j k (by rw [← hjk]; ring)

theorem eventually_source
    (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z v : ℂ)
    (hv : U.coord (z + v) ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    ∀ᶠ v' in 𝓝 v, U.coord (z + v') ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source :=
  ((U.coord_continuous.comp (continuous_const.add continuous_id)).continuousAt).preimage_mem_nhds
    ((complexFibreLineFrameChart C σ hSmooth _ i).open_source.mem_nhds hv)

/-! ### `greenReg` -/

/-- **Curvature off the lattice**: `H` is `C²` with `ΔH = -2π/b`. -/
theorem greenReg (z v : ℂ) (hv : ∀ j k : ℤ, v ≠ j + k * U.τ) :
    ContDiffAt ℝ 2 (U.logGreen P hConnected z) v ∧
      Δ (U.logGreen P hConnected z) v = -2 * Real.pi / U.τ.im := by
  set q := U.coord z
  set p := U.coord (z + v)
  have hpq : p ≠ q := U.coord_ne_of_offLattice hv
  set i := complexFibreCanonicalUnitFrameChart C σ p
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hp : p ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  obtain ⟨s, hs⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A
    hConnected q p hpq
  set g : ℂ → ℂ := complexFibreScalarInChart C σ hSmooth s.val p
  set f : ℂ → ℝ := (-Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ g
  set T := U.chartMap i z
  have hT : AnalyticAt ℂ T v := U.chartMap_analyticAt i z v hp
  have hTv : φ.symm (T v) = p := φ.left_inv hp
  have hTt : T v ∈ φ.target := φ.map_source hp
  -- the potential's germ at `p`, read through `T`
  have hcont : ContinuousAt (fun v' => U.coord (z + v')) v :=
    (U.coord_continuous.comp (continuous_const.add continuous_id)).continuousAt
  have hH : U.logGreen P hConnected z =ᶠ[𝓝 v] f ∘ T := by
    filter_upwards [U.eventually_source i z v hp, hcont.preimage_mem_nhds hs,
      hcont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hpq)]
      with v' hsrc hsv hne
    simp only [mem_preimage, mem_setOf_eq] at hsv
    have hne' : U.coord (z + v') ≠ q := hne
    unfold logGreen
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q _ hne',
      Real.log_exp, hsv]
    show -(s.val (U.coord (z + v'))).re = -(s.val ((complexFibreGlobalChartAt C σ hSmooth p).symm
      (φ (U.coord (z + v'))))).re
    rw [show (complexFibreGlobalChartAt C σ hSmooth p).symm (φ (U.coord (z + v'))) =
      U.coord (z + v') from φ.left_inv hsrc]
  have hgC : ContDiffAt ℝ ∞ g (T v) :=
    complexFibreScalarInChart_contDiffAt C σ hSmooth s.val p (T v) s.property hTt.1
  have hg2 : ContDiffAt ℝ 2 g (T v) := hgC.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfC : ContDiffAt ℝ 2 f (T v) :=
    (-Complex.reCLM : ℂ →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hg2
  have hTC : ContDiffAt ℝ 2 T v := (hT.contDiffAt (n := 2)).restrict_scalars ℝ
  refine ⟨(hfC.comp v hTC).congr_of_eventuallyEq hH, ?_⟩
  rw [(laplacian_congr_nhds hH).eq_of_nhds,
    ArithCoh.Analysis.laplacian_comp_holomorphic hT hfC]
  -- `Δ f (T v) = -2π A_i(T v) / V`
  have hΔf : Δ f (T v) = (-Δ g (T v)).re := by
    show Δ ((-Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ g) (T v) = _
    rw [hg2.laplacian_CLM_comp_left]
    simp
  have hgerm : complexFibreScalarInChart C σ hSmooth
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) i.center =ᶠ[𝓝 (T v)] g := by
    have hc : Tendsto φ.symm (𝓝 (T v)) (𝓝 p) := by
      simpa [hTv] using (φ.symm.continuousAt hTt).tendsto
    filter_upwards [hs.comp_tendsto hc] with w hw
    exact hw
  have h3 := faltingsElliptic_fibrePotential_chart_laplacian C σ hSmooth P A hConnected q i (T v)
    hTt (by rw [hTv]; exact hpq)
  rw [chartClassical_laplacian_congr hgerm, chartClassical_laplacian_eq_mathlib] at h3
  rw [hΔf, h3]
  have hflat := U.chartMap_flat i z v hp
  have hV := U.area_eq P
  have hb := U.im_pos
  have hc := U.density_pos
  simp only [smul_eq_mul]
  have hre : ((2 * (Real.pi : ℂ) * (A.weight i (T v) : ℂ) /
      (faltingsEllipticFibreArea C σ hSmooth P A : ℂ))).re =
      2 * Real.pi * A.weight i (T v) / faltingsEllipticFibreArea C σ hSmooth P A := by
    rw [show (2 * (Real.pi : ℂ) * (A.weight i (T v) : ℂ) /
      (faltingsEllipticFibreArea C σ hSmooth P A : ℂ)) =
        ((2 * Real.pi * A.weight i (T v) / faltingsEllipticFibreArea C σ hSmooth P A : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  rw [Complex.neg_re, hre, hV]
  field_simp
  linear_combination -hflat

/-! ### `greenSing` -/

/-- **Logarithmic singularity**: `H(v) = log|v| + k(v)` near `0`, `k` of class `C²`. -/
theorem greenSing (z : ℂ) :
    ∃ k : ℂ → ℝ, ContDiffAt ℝ 2 k 0 ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℂ), U.logGreen P hConnected z v = Real.log ‖v‖ + k v := by
  set q := U.coord z
  set i := complexFibreCanonicalUnitFrameChart C σ q
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hq : q ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
  have hq0 : U.coord (z + 0) ∈ φ.source := by rw [add_zero]; exact hq
  set T := U.chartMap i z
  have hT : AnalyticAt ℂ T 0 := U.chartMap_analyticAt i z 0 hq0
  have hT0 : T 0 = φ q := by show φ (U.coord (z + 0)) = φ q; rw [add_zero]
  have hTt : T 0 ∈ φ.target := by rw [hT0]; exact φ.map_source hq
  -- `T'(0) ≠ 0` from flatness
  have hd0 : deriv T 0 ≠ 0 := by
    intro h
    have := U.chartMap_flat i z 0 hq0
    rw [h, norm_zero] at this
    have := U.density_pos
    simp_all
  -- `D = dslope T 0` is analytic and nonvanishing at `0`
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hT.eventually_analyticAt
  have hDd : DifferentiableOn ℂ (dslope T 0) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).2
      fun w hw => (hball w hw).differentiableAt.differentiableWithinAt
  have hD : AnalyticAt ℂ (dslope T 0) 0 := hDd.analyticAt (Metric.ball_mem_nhds 0 hr)
  have hD0 : dslope T 0 0 ≠ 0 := by rw [dslope_same]; exact hd0
  set reg := complexFibreLogRegularPart C σ hSmooth P A hConnected q
  refine ⟨fun v => Real.log ‖dslope T 0 v‖ - (reg.val (φ.symm (T v))).re, ?_, ?_⟩
  · have h1 := (hD.harmonicAt_log_norm hD0).1
    have hgC : ContDiffAt ℝ ∞ (complexFibreScalarInChart C σ hSmooth reg.val q) (T 0) :=
      complexFibreScalarInChart_contDiffAt C σ hSmooth reg.val q (T 0) reg.property hTt.1
    have hTC : ContDiffAt ℝ 2 T 0 := (hT.contDiffAt (n := 2)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 2 (fun v => (complexFibreScalarInChart C σ hSmooth reg.val q (T v)).re)
        0 :=
      Complex.reCLM.contDiff.contDiffAt.comp 0
        ((hgC.of_le (WithTop.coe_le_coe.mpr le_top)).comp 0 hTC)
    exact h1.sub h2
  · -- the chart factorization, pulled back through `T`
    have hfac := complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A hConnected q
    have hTc : Tendsto T (𝓝 0) (𝓝 (φ q)) := by
      rw [← hT0]; exact hT.continuousAt.tendsto
    have hfac' := hTc.eventually hfac
    have hrad : 0 < min 1 U.τ.im := lt_min one_pos U.im_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfac',
      nhdsWithin_le_nhds (U.eventually_source i z 0 hq0),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hrad)] with v hv0 hvf hvs hvb
    have hv0' : v ≠ 0 := hv0
    have hleft : φ.symm (T v) = U.coord (z + v) := φ.left_inv hvs
    -- `T v ≠ φ q`
    have hTne : T v ≠ φ q := by
      intro h
      have hc : U.coord (z + v) = q := φ.injOn hvs hq h
      obtain ⟨j, k, hjk⟩ := (U.coord_eq_iff _ _).1 hc
      refine faltingsElliptic_small_not_mem_lattice U.im_pos hv0' (by simpa using hvb) j k ?_
      rw [← hjk]; ring
    have hslope : T v - φ q = v * dslope T 0 v := by
      rw [dslope_of_ne _ hv0', slope_def_field, hT0, sub_zero]
      field_simp
    have hDv : dslope T 0 v ≠ 0 := by
      intro h; apply hTne; rw [← sub_eq_zero, hslope, h, mul_zero]
    have hvf' : complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q (φ.symm (T v)) =
        ‖T v - φ q‖ * Real.exp (-(reg.val (φ.symm (T v))).re) := hvf
    unfold logGreen
    rw [← hleft, hvf', Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hTne))
      (Real.exp_pos _).ne', Real.log_exp, hslope, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 hv0') (norm_ne_zero_iff.2 hDv)]
    ring

/-! ### `greenMean` -/

/-- **Mean zero**: `∫_{(0,1]²} H(s + tτ) ds dt = 0`. -/
theorem greenMean (z : ℂ) :
    ∫ x, U.logGreen P hConnected z ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)
      ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) = 0 := by
  set q := U.coord z
  set Pot := complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q
  have h0 := complexFibreNormalizedLogPotential_integral C σ hSmooth P A hConnected q
  rw [U.integral_areaMeasure P z Pot
    (complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected q).aestronglyMeasurable,
    faltingsEllipticFundDomain_setIntegral_translate, faltingsEllipticFundDomain_zero
    U.im_pos.ne'] at h0
  have h1 : ∫ v in faltingsEllipticParallelogram U.τ, Pot (U.coord (z + v)) = 0 :=
    (smul_eq_zero.1 h0).resolve_left U.density_pos.ne'
  have h2 := faltingsElliptic_integral_parallelogram U.im_pos (fun v => Pot (U.coord (z + v)))
  rw [h1, smul_zero] at h2
  -- `Pot` is real
  have hreal : ∀ p, Pot p = ((Pot p).re : ℂ) := fun p =>
    Complex.ext rfl (by
      rw [Complex.ofReal_im]; exact complexFibreNormalizedLogPotential_im C σ hSmooth P A hConnected q p)
  have h3 : ∫ x, (Pot (U.coord (z + ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)))).re
      ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) = 0 := by
    have : (∫ x, ((Pot (U.coord (z + ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)))).re : ℂ)
        ∂(ArithCoh.Theta.cubeMeasure (Fin 2))) = 0 := by
      calc _ = ∫ x, Pot (U.coord (z + ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)))
            ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) := by
            congr 1; funext x; exact (hreal _).symm
        _ = 0 := h2.symm
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hae : (fun x : Fin 2 → ℝ => U.logGreen P hConnected z ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)) =ᵐ[
      ArithCoh.Theta.cubeMeasure (Fin 2)]
      fun x => -(Pot (U.coord (z + ((x 0 : ℂ) + (x 1 : ℂ) * U.τ)))).re := by
    filter_upwards [faltingsElliptic_cube_ae_offLattice U.im_pos] with x hx
    unfold logGreen
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q _
      (U.coord_ne_of_offLattice hx), Real.log_exp]
  rw [integral_congr_ae hae, integral_neg, h3, neg_zero]

/-! ### The identification -/

/-- **E03 identification**: `G(coord z, coord w) = exp g_τ(z - w)` for distinct points. -/
theorem green_eq (z w : ℂ) (hne : U.coord z ≠ U.coord w) :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (U.coord z) (U.coord w) =
      Real.exp (faltingsEllipticTorusGreen U.τ (z - w)) := by
  have hper : ∀ c : ℂ, (∃ j k : ℤ, c = j + k * U.τ) →
      Function.Periodic (U.logGreen P hConnected z) c := by
    rintro c ⟨j, k, hc⟩ u
    unfold logGreen
    congr 2
    exact (U.coord_eq_iff _ _).2 ⟨j, k, by rw [hc]; ring⟩
  obtain ⟨k, hk, hsing⟩ := U.greenSing P hConnected z
  have hid := faltingsEllipticTorusGreen_eq_of_isGreen U.im_pos (hper 1 ⟨1, 0, by simp⟩)
    (hper U.τ ⟨0, 1, by simp⟩) (U.greenReg P hConnected z) hk hsing (U.greenMean P hConnected z)
  have hoff : ∀ j k : ℤ, w - z ≠ j + k * U.τ := fun j k h =>
    hne ((U.coord_eq_iff _ _).2 ⟨-j, -k, by push_cast; linear_combination -h⟩)
  have hpos := complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected (U.coord z)
    (U.coord w) (Ne.symm hne)
  have hH : U.logGreen P hConnected z (w - z) = Real.log
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (U.coord z) (U.coord w)) := by
    simp only [logGreen, add_sub_cancel]
  rw [← Real.exp_log hpos, ← hH, hid _ hoff, ← faltingsEllipticTorusGreen_neg U.im_pos, neg_sub]

end FaltingsEllipticFibreUniformization

end ArithCoh.Faltings.Elliptic
