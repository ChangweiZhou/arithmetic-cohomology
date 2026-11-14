module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperatorDensity

/-!
# Normalization audit: AtlasPort collar energy vs. `cylEnergy` (gluing route, B4b/B6)

**Result: the AtlasPort energy of a section supported in the collar equals `cylEnergy`
(no `(2π)⁻¹`). Consequently the true annulus DtN is `N_ann(μ) = 2π · annulusDtNOp τ μ L`, i.e.
`⟪N_ann φ, φ⟫ = 2π · annulusModeQuad τ μ L φ`.**

The chain of normalizations:

1. *Partition sum* (`complexFibreIntegratedDbarEnergy_eq_chart`,
   `complexFibreIntegratedScalarEnergy_eq_chart`, proved here from
   `complexFibreSupportedDensity_partition_integral`): for a section whose coefficients vanish
   over the complement of chart `j`, `Σᵢ ∫ χᵢ ρᵢ dz = ∫ ρⱼ dz` (Lebesgue measure `dx dy` on
   the chart plane; the partition of unity sums to `1`, transition Jacobians `|T'|²`).
2. *Flat collar densities* (`CollarDtNFlatLink`): `e^{2s} H|∂̄F|² = ¼|∂_sG + i∂_θG|²`,
   `e^{2s} A H|F|² = |G|²`, `G = cylFrame ½ F`.
3. *Change of variables* `dx dy = e^{2s} ds dθ` (`integral_cyl_eq`, `θ ∈ (-π, π)`), with the
   integrability certificate `integrableOn_polar_of_continuous` (continuity from
   `continuous_of_continuousOn_of_eq_zero_off`). Together:
   `flatCollar_integratedDbarEnergy_eq`:
   `complexFibreIntegratedDbarEnergy = ∫_{s∈[log 4|τ|, log ¼]} ∫_{-π}^{π} ¼|∂_sG + i∂_θG|²`;
   `flatCollar_integratedScalarEnergy_eq`:
   `complexFibreIntegratedScalarEnergy = ∫_{s∈[log 4|τ|, log ¼]} ∫_{-π}^{π} |G|²`.
   These are the two summands of `cylEnergy` (after the shift `s ↦ s + a`), with **no**
   `(2π)⁻¹`; and `atlasClosedForm.qt μ u u = ∂̄-energy + μ · L²-energy`
   (`atlasClosedForm_q_ofSmooth`, `atlasClosedForm_ι_ofSmooth`).
4. *Trace normalization*: `traceCoord c f n = √w_{n+τ} · gₙ(log r₀)` with
   `gₙ = cylMode = fourierCoeffOn` the **normalized** coefficient `(2π)⁻¹ ∫_{-π}^{π}`
   (`traceCoord_eq_cylMode`, `modeValue_traceCoord`). Parseval (`hasSum_modeEnergy`) then gives
   `Σₙ modeEnergy = (2π)⁻¹ cylEnergy`, and `cylEnergy_annulusMinimizer` /
   `cylEnergy_annulusMinimizer_eq_two_pi_mul`: minimal `cylEnergy = 2π · modeQuad`.

Hence the minimal AtlasPort annulus energy with trace `φ` is `2π · annulusModeQuad φ`, and
`admissibleEnergies` / `annulusModeQuad_isLeast` (which carry the explicit `(2π)⁻¹`) describe
`(2π)⁻¹ ×` AtlasPort energies. In particular the Dirichlet-principle hypotheses of
`twoCircle_inner_R_eq` (`CollarDtNAnnulus`, stated with `Q = annulusModeQuad`) are the
**wrong normalization** for the AtlasPort annulus piece; the correct ones use
`Q = 2π · annulusModeQuad`, for which `annulus_R_eq_smul_annulusDtNOp` /
`ClosedSplitting.R_eq_add_smul_annulusDtNOp` (with `c = 2π`) give
`Fa.R μ = 2π • annulusDtNOp τ μ L` and `F.R μ = Fo.R μ + 2π • annulusDtNOp τ μ L`.

Not done here: the hypotheses `hsupp`/`hcol` (support in the collar) are stated for smooth
sections; constructing the actual annulus piece `Fa` of a `ClosedSplitting` (restriction of the
completed graph to the annulus) and verifying its Dirichlet principle for *graph* elements (not
just smooth sections) is the remaining link.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Step 1: chart collapse of the integrated energies -/

section ChartCollapse

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)

/-- The real version of `complexFibreSupportedDensity_partition_integral`. -/
theorem partition_integral_real (j : 𝔛.ι) (ρ : 𝔛.ι → ℂ → ℝ)
    (hzero : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → ρ i z = 0)
    (hreceiving : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉
        (complexFibreLineFrameChart 𝔛 j).source → ρ i z = 0)
    (htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      ρ i z = Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        ρ j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z))
    (hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      complexFibrePartitionChartWeight 𝔛 P i z * ρ i.val z)) :
    (∑ i : P.frames, ∫ z : ℂ, complexFibrePartitionChartWeight 𝔛 P i z * ρ i.val z) =
      ∫ z : ℂ, ρ j z := by
  have h := complexFibreSupportedDensity_partition_integral 𝔛 P j (fun i z => (ρ i z : ℂ))
    (fun i z hz => by simp [hzero i z hz]) (fun i z hz hj => by simp [hreceiving i z hz hj])
    (fun i z hz => by simp only [htransport i z hz, Complex.ofReal_mul])
    (fun i => by simpa only [RCLike.ofReal_mul] using (hint i).ofReal (𝕜 := ℂ))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← integral_complex_ofReal, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

variable (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **Chart collapse of the ∂̄-energy**: a section whose ∂̄-coefficients vanish over the
complement of the chart `j` has AtlasPort ∂̄-energy `∫ H_j |∂̄F_j|² dx dy` (Lebesgue measure on
the chart plane; the partition of unity sums out). -/
theorem complexFibreIntegratedDbarEnergy_eq_chart (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 j).source →
        complexFibreOriginalLineDbarCoefficient 𝔛 f i z = 0) :
    complexFibreIntegratedDbarEnergy 𝔛 P H f =
      ∫ z : ℂ, complexFibreLineDbarEnergyDensity 𝔛 H f j z := by
  classical
  refine partition_integral_real 𝔛 P j _ (fun i z hz => ?_) (fun i z hz hj => ?_)
    (fun i z hz => complexFibreLineDbarEnergyDensity_transition 𝔛 H f i j hz)
    (fun i => complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H f i)
  · simp [complexFibreLineDbarEnergyDensity, complexFibreOriginalLineDbarCoefficient, hz]
  · simp [complexFibreLineDbarEnergyDensity, hsupp i z hz hj]

/-- **Chart collapse of the `L²` energy.** -/
theorem complexFibreIntegratedScalarEnergy_eq_chart
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι)
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 j).source →
        complexFibreOriginalLineCoefficient 𝔛 f i z = 0) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H f =
      ∫ z : ℂ, complexFibreLineScalarEnergyDensity 𝔛 A H f j z := by
  classical
  refine partition_integral_real 𝔛 P j _ (fun i z hz => ?_) (fun i z hz hj => ?_)
    (fun i z hz => complexFibreLineScalarEnergyDensity_transition 𝔛 A H f i j hz)
    (fun i => complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H f i)
  · simp [complexFibreLineScalarEnergyDensity, complexFibreOriginalLineCoefficient, hz]
  · simp [complexFibreLineScalarEnergyDensity, hsupp i z hz hj]

end ChartCollapse

/-! ### Step 2: `dz = e^{2s} ds dθ` with an integrability certificate -/

section Polar

theorem continuous_of_continuousOn_of_eq_zero_off {Ψ : ℂ → ℝ} {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (hc : ContinuousOn Ψ U) (h0 : ∀ z, z ∉ K → Ψ z = 0) :
    Continuous Ψ := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ U
  · exact hc.continuousAt (hU.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKU h)
    have hev : Ψ =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hzK) fun w hw => h0 w hw
    rw [continuousAt_congr hev]
    exact continuousAt_const

theorem integrableOn_polar_of_continuous {Ψ : ℂ → ℝ} (hΨ : Continuous Ψ) {R : ℝ}
    (h0 : ∀ z, R < ‖z‖ → Ψ z = 0) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have e : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p =>
        (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [e]; fun_prop
  have hg : Continuous fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p) :=
    continuous_fst.smul (hΨ.comp hpc)
  have hK : IsCompact (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  refine (hg.continuousOn.integrableOn_compact hK).of_forall_diff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hR : R < p.1 := by
    by_contra hle
    exact h3 ⟨⟨le_of_lt h1, not_lt.mp hle⟩, ⟨le_of_lt h2.1, le_of_lt h2.2⟩⟩
  have : Ψ (Complex.polarCoord.symm p) = 0 := h0 _ (by
    rw [Complex.norm_polarCoord_symm, abs_of_pos h1]; exact hR)
  rw [this, smul_zero]

end Polar

/-! ### Step 3: the plumbing collar -/

section Collar

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Gluing.NeckTrace
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

/-- The closed collar `{4|τ| ≤ |z| ≤ ¼}` of the neck chart. -/
def collarSet : Set ℂ := {z | 4 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 4}

theorem isClosed_collarSet : IsClosed (collarSet τ) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- The collar log-interval `[log 4|τ|, log ¼]`. -/
def collarLogInterval : Set ℝ := Icc (Real.log (4 * ‖τ.value‖)) (Real.log (1 / 4))

theorem cyl_mem_collarSet_iff (s θ : ℝ) : cyl s θ ∈ collarSet τ ↔ s ∈ collarLogInterval τ := by
  have ht : 0 < 4 * ‖τ.value‖ := by have := norm_pos_iff.mpr τ.nonzero; positivity
  simp only [collarSet, collarLogInterval, mem_setOf_eq, mem_Icc, norm_cyl]
  rw [← Real.exp_log ht, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), Real.exp_le_exp,
    Real.exp_le_exp, Real.exp_log ht, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]

/-- The `s`-derivative of the cylinder-frame section. -/
def collarFrameS (F : ℂ → ℂ) (s θ : ℝ) : ℂ := deriv (fun s => cylFrame (1 / 2) F s θ) s

/-- The `θ`-derivative of the cylinder-frame section. -/
def collarFrameΘ (F : ℂ → ℂ) (s θ : ℝ) : ℂ := deriv (fun θ => cylFrame (1 / 2) F s θ) θ

variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

/-- **Normalization audit, ∂̄-part.** For a smooth section of the flat-neck spin line whose
∂̄-coefficients vanish off the neck chart (`hsupp`) and, in the neck chart, off the collar
(`hcol`), the AtlasPort ∂̄-energy is the flat-cylinder energy **without** any `(2π)⁻¹`:
`complexFibreIntegratedDbarEnergy = ∫_{s ∈ [log 4|τ|, log ¼]} ∫_{-π}^{π} ¼ |∂_s G + i ∂_θ G|²`,
`G = cylFrame ½ F`. -/
theorem flatCollar_integratedDbarEnergy_eq
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineDbarCoefficient _ f i z = 0)
    (hcol : ∀ z, z ∉ collarSet τ →
      complexFibreOriginalLineDbarCoefficient _ f (Sum.inr ()) z = 0) :
    complexFibreIntegratedDbarEnergy _ Pt (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f =
      ∫ s in collarLogInterval τ, ∫ θ in -Real.pi..Real.pi,
        1 / 4 * ‖collarFrameS (chartRep _ f (Sum.inr ())) s θ +
          Complex.I * collarFrameΘ (chartRep _ f (Sum.inr ())) s θ‖ ^ 2 := by
  set Ψ := complexFibreLineDbarEnergyDensity _
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ())
  have h0 : ∀ z, z ∉ collarSet τ → Ψ z = 0 := fun z hz => by
    simp [Ψ, complexFibreLineDbarEnergyDensity, hcol z hz]
  have hΨ : Continuous Ψ :=
    continuous_of_continuousOn_of_eq_zero_off (complexFibreLineFrameChart _ _).open_target
      (isClosed_collarSet τ) (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts hz.1 hz.2)
      (complexFibreLineDbarEnergyDensity_continuousOn _ _ f _) h0
  have hint := integrableOn_polar_of_continuous hΨ (R := 1 / 4) fun z hz =>
    h0 z fun h => by linarith [h.2]
  rw [complexFibreIntegratedDbarEnergy_eq_chart _ Pt _ f _ hsupp, integral_cyl_eq Ψ hint,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := collarLogInterval τ)]
  · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hb := (cyl_mem_collarSet_iff τ s θ).mpr hs
    have hd := chartRep_differentiableAt B τ S P e₁ e₂ he₁ he₂ hcharts f hb.1 hb.2
    exact flatCollar_dbarDensity_cyl B τ S P e₁ e₂ he₁ he₂ hcharts A f hs.1 hs.2
      (hasDerivAt_cylFrame_s hd).differentiableAt.hasDerivAt
      (hasDerivAt_cylFrame_θ hd).differentiableAt.hasDerivAt
  · intro s hs
    have : ∀ θ, Real.exp s ^ 2 * Ψ (cyl s θ) = 0 := fun θ => by
      rw [h0 _ (fun h => hs ((cyl_mem_collarSet_iff τ s θ).mp h)), mul_zero]
    simp only [this, intervalIntegral.integral_zero]

/-- **Normalization audit, `L²` part**: `complexFibreIntegratedScalarEnergy =
∫_{s ∈ [log 4|τ|, log ¼]} ∫_{-π}^{π} |G|²`, again without `(2π)⁻¹`. -/
theorem flatCollar_integratedScalarEnergy_eq
    (hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart _ i).target →
      (complexFibreLineFrameChart _ i).symm z ∉
        (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
          (Sum.inr ())).source →
        complexFibreOriginalLineCoefficient _ f i z = 0)
    (hcol : ∀ z, z ∉ collarSet τ → complexFibreOriginalLineCoefficient _ f (Sum.inr ()) z = 0) :
    complexFibreIntegratedScalarEnergy _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f =
      ∫ s in collarLogInterval τ, ∫ θ in -Real.pi..Real.pi,
        ‖cylFrame (1 / 2) (chartRep _ f (Sum.inr ())) s θ‖ ^ 2 := by
  set Ψ := complexFibreLineScalarEnergyDensity _ (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f (Sum.inr ())
  have h0 : ∀ z, z ∉ collarSet τ → Ψ z = 0 := fun z hz => by
    simp [Ψ, complexFibreLineScalarEnergyDensity, hcol z hz]
  have hΨ : Continuous Ψ :=
    continuous_of_continuousOn_of_eq_zero_off (complexFibreLineFrameChart _ _).open_target
      (isClosed_collarSet τ) (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts hz.1 hz.2)
      (complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _) h0
  have hint := integrableOn_polar_of_continuous hΨ (R := 1 / 4) fun z hz =>
    h0 z fun h => by linarith [h.2]
  rw [complexFibreIntegratedScalarEnergy_eq_chart _ Pt _ _ f _ hsupp, integral_cyl_eq Ψ hint,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := collarLogInterval τ)]
  · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact flatCollar_scalarDensity_cyl B τ S P e₁ e₂ he₁ he₂ hcharts A f hs.1 hs.2
  · intro s hs
    have : ∀ θ, Real.exp s ^ 2 * Ψ (cyl s θ) = 0 := fun θ => by
      rw [h0 _ (fun h => hs ((cyl_mem_collarSet_iff τ s θ).mp h)), mul_zero]
    simp only [this, intervalIntegral.integral_zero]

end Collar

/-! ### Step 4: consequence for `N_ann` — the factor `2π` -/

section Identification

open Krein

variable {V Va Vo H Ha Ho : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup Ha] [InnerProductSpace ℝ Ha] [CompleteSpace Ha]

/-- At the minimizer, the flat-cylinder energy is `2π ×` the explicit form. -/
theorem cylEnergy_annulusMinimizer_eq_two_pi_mul {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {x y : ℤ → ℂ} (hxy : Summable (bdryWeight x y)) :
    cylEnergy μ L (annulusMinimizer τ μ L x y) (annulusMinimizerS τ μ L x y)
      (annulusMinimizerθ τ μ L x y) = 2 * Real.pi * modeQuad τ μ L x y := by
  rw [← cylEnergy_annulusMinimizer hL hμ hxy]
  field_simp

/-- **Operator identification of the annulus DtN with normalization constant `c`**: if the
annulus form satisfies the Dirichlet principle for `c · annulusModeQuad`, then
`Fa.R μ = c • annulusDtNOp τ μ L`. By the normalization audit (`flatCollar_integrated*Energy_eq`:
AtlasPort energy `= cylEnergy`, not `(2π)⁻¹ cylEnergy`; `cylEnergy_annulusMinimizer`:
`(2π)⁻¹ cylEnergy = modeQuad`), the constant for the AtlasPort collar is **`c = 2π`**. -/
theorem annulus_R_eq_smul_annulusDtNOp (Fa : ClosedForm Va TwoCircleTraceSpace Ha) {τ μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (c : ℝ)
    (hle : ∀ φ (w : Va), Fa.γ w = φ → c * annulusModeQuad τ μ L φ ≤ Fa.qt μ w w)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt μ w w = c * annulusModeQuad τ μ L φ) :
    Fa.R μ = c • annulusDtNOp τ μ L := by
  have hq : ∀ φ, ⟪(c • annulusDtNOp τ μ L) φ, φ⟫_ℝ = c * annulusModeQuad τ μ L φ := fun φ => by
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left, inner_annulusDtNOp_self τ hμ hL]
  rw [Fa.R_of_pos hμ]
  refine dtn_eq_of_dirichlet_principle (Fa.toFormData μ hμ) (fun φ ψ => ?_)
    (fun φ w hw => (hq φ).symm ▸ hle φ w hw) (fun φ => ?_)
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_left, inner_annulusDtNOp_left, real_inner_comm]
  · obtain ⟨w, hw, he⟩ := hatt φ
    exact ⟨w, hw, he.trans (hq φ).symm⟩

/-- **`R(μ) = N_out(μ) + c • annulusDtNOp`** for a splitting along the cut whose annulus piece
satisfies the Dirichlet principle for `c · annulusModeQuad` (`c = 2π` for the AtlasPort collar). -/
theorem ClosedSplitting.R_eq_add_smul_annulusDtNOp {F : ClosedForm V TwoCircleTraceSpace H}
    {Fo : ClosedForm Vo TwoCircleTraceSpace Ho} {Fa : ClosedForm Va TwoCircleTraceSpace Ha}
    (X : ClosedSplitting F Fo Fa) {τ μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (c : ℝ)
    (hle : ∀ φ (w : Va), Fa.γ w = φ → c * annulusModeQuad τ μ L φ ≤ Fa.qt μ w w)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt μ w w = c * annulusModeQuad τ μ L φ) :
    F.R μ = Fo.R μ + c • annulusDtNOp τ μ L := by
  rw [X.R_eq hμ, annulus_R_eq_smul_annulusDtNOp Fa hμ hL c hle hatt]

end Identification

end ArithCoh.Jorgenson.Gluing.CollarDtN
