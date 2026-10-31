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
  linear_combination (2 * Real.pi) * hflat

end FaltingsEllipticFibreUniformization

end ArithCoh.Faltings.Elliptic
