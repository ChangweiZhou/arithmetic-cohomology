import FaltingsArakelovAdmissibleOmegaGreenLaplacian
import RequestProject.Archimedean.ComplexFibreSmoothPartitions
import RequestProject.Archimedean.ComplexFibreSmoothScalarBilinearGreen
import RequestProject.Archimedean.ComplexFibreGlobalAreaIntegral

/-! # M4 (G05): the residue metric on ω is admissible for μ_Ar

Faltings, *Calculus on arithmetic surfaces*, p. 394 (Arakelov): for `A = μ_Ar` the residue metric
`‖dz‖(P) = lim_{Q→P} |z(Q) - z(P)| / G(P,Q)` on `ω` has `c₁(ω̂_res) = (2g-2) μ_Ar`.

## Main results

* `arakelovOmegaResidueMetric_framed_admissibleOfDegree` (d6 form): the framed residue metric
  `(ArakelovOmegaMetric.residueMetric …).framed` is `AdmissibleOfDegree` `(2g_an - 2) · V` for
  `A = μ_Ar`, with `g_an = dim H⁰(X_σ, Ω¹)` (`complexFibreAnalyticGenus`).
* `arakelovOmegaResidueMetric_omegaAdmissible` (d2 form): `OmegaAdmissible` for the d2 instance
  `ArakelovOmegaMetric.residueMetric` at `A = μ_Ar`.

## Hypotheses (all named; nothing else is assumed)

* `hbpf : ComplexFibreHolomorphicOneFormsBasePointFree` — the input of μ_Ar (M3);
* `ArakelovGreenDiagonalRegularization` (research-scale; step 3);
* `ArakelovGreenBergmanIdentity` (research-scale; steps 1–2);
* `ArakelovOmegaFrameChartCompatible` (infrastructure);
* `ArakelovOmegaGenusComparison` (only for the d2 form, whose genus is `dim_K H¹(X_K, O)`).

## Proof (step 4, proved here)

Near each `x` in the frame domain of `c`, in the chart `z_x`,
`log ‖dz_c‖ = log |b| - H(η, η)` (rr/FaltingsArakelovAdmissibleOmegaResidue.lean), so
`Δ_E log ‖dz_c‖ = -Δ_E H(η,η) = 4π A - 4π Σ_a |ω_a|² = 4π (1 - g) A`
(rr/FaltingsArakelovAdmissibleOmegaGreenLaplacian.lean, with `V = 1` and `Σ |ω_a|² = g A`), hence
`Δ_F log ‖dz_c‖ = -(2π A)⁻¹ Δ_E log ‖dz_c‖ = 2g - 2` pointwise. A smooth cutoff `ρ = 1` near
`supp φ` with support in the frame domain turns `log ‖dz_c‖` into a global smooth `ũ`, and the
symmetry of `Δ_F` (`complexFibreSmoothScalarFaltingsLaplacian_real_bilinear`) gives
`∫ log ‖dz_c‖ Δ_F φ = ∫ (Δ_F ũ) φ = (2g - 2) ∫ φ`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff Manifold
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaAdmPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaAdmPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance arakelovOmegaAdmPointBorelSpace :
    BorelSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := ⟨rfl⟩

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C.toProjectiveFlatRelativeCurve σ hSmooth)

local notation "Aar" => complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf
local notation "μAr" => complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P
  (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
local notation "gAn" => complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth

/-- `μ_Ar` has total mass one. -/
theorem arakelovArakelovArea_real_univ [Nonempty Pt] : Measure.real μAr univ = 1 := by
  have h := complexFibreGlobalAreaMeasure_integral C₀ σ hSmooth O P Aar (fun _ => (1 : ℂ))
    continuous_const
  rw [integral_const, Complex.real_smul, mul_one] at h
  have hr : (∑ i : P.frames, ∫ z : ℂ,
      (complexFibrePartitionChartWeight C₀ σ hSmooth O P i z * (Aar).weight i.val z) • (1 : ℂ)) =
      ((∑ i : P.frames, ∫ z : ℂ,
        complexFibrePartitionChartWeight C₀ σ hSmooth O P i z * (Aar).weight i.val z : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_complex_ofReal]
    simp only [Complex.real_smul, mul_one]
  rw [hr, complexFibreArakelovAreaDensity_weight,
    complexFibreArakelovAreaWeight_integral_one C₀ σ hSmooth hbpf P] at h
  exact_mod_cast h

/-- **Pointwise curvature in a chart** (conditional on the named Props
`ArakelovGreenDiagonalRegularization`, `ArakelovGreenBergmanIdentity`,
`ArakelovOmegaFrameChartCompatible`, and on `hbpf`): near `z_x(x)`, `log ‖dz_c‖ ∘ z_x⁻¹` is a
smooth `F` with `Δ_E F = 4π (1 - g) A_Ar`. -/
theorem arakelovOmegaResidue_chart_laplacian [Nonempty Pt]
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P Aar hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P Aar hConnected)
    (hB : ArakelovOmegaFrameChartCompatible C σ hSmooth) (c x : Pt)
    (hx : x.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    ∃ F : ℂ → ℝ, ContDiffAt ℝ ∞ F (arakelovOmegaChart C σ hSmooth x x) ∧
      (fun q => (ArakelovOmegaMetric.residueMetric C σ hSmooth P Aar hConnected).frameLogNorm
          C σ hSmooth P Aar hConnected c q) ∘ (arakelovOmegaChart C σ hSmooth x).symm
        =ᶠ[𝓝 (arakelovOmegaChart C σ hSmooth x x)] F ∧
      localEuclideanLaplacian (fun η => (F η : ℂ)) (arakelovOmegaChart C σ hSmooth x x) =
        ((4 * Real.pi * (1 - (gAn : ℝ)) * complexFibreArakelovAreaWeight C₀ σ hSmooth
          (complexFibreCanonicalUnitFrameChart C₀ σ x) (arakelovOmegaChart C σ hSmooth x x) : ℝ) : ℂ) := by
  obtain ⟨N, H, hxN, hR⟩ := hReg x
  obtain ⟨b, hba, hb0, hev⟩ := arakelovOmegaResidueMetric_frameLogNorm_chart C σ hSmooth P Aar
    hConnected hB c x hx N H hR hxN
  set z₀ := arakelovOmegaChart C σ hSmooth x x
  let i := complexFibreCanonicalUnitFrameChart C₀ σ x
  have hHr : ContDiffAt ℝ ∞ H (z₀, z₀) :=
    (hR.2.2.1.contDiffAt (prod_mem_nhds (hR.1.mem_nhds hxN) (hR.1.mem_nhds hxN))).of_le
      (by exact_mod_cast le_top)
  have hdiag : ContDiffAt ℝ ∞ (fun η : ℂ => ((η, η) : ℂ × ℂ)) z₀ :=
    (contDiff_id.prodMk contDiff_id).contDiffAt
  have hHd : ContDiffAt ℝ ∞ (fun η => H (η, η)) z₀ :=
    ContDiffAt.comp (g := H) (f := fun η : ℂ => ((η, η) : ℂ × ℂ)) z₀ hHr hdiag
  have hLb := arakelovContDiffAt_log_norm hba hb0
  refine ⟨fun η => Real.log ‖b η‖ - H (η, η), hLb.sub hHd, hev, ?_⟩
  -- the Laplacian
  have hfun : (fun η => ((Real.log ‖b η‖ - H (η, η) : ℝ) : ℂ)) =
      fun η => ((Real.log ‖b η‖ : ℝ) : ℂ) + (-(ContinuousLinearMap.id ℝ ℂ)) ((H (η, η) : ℝ) : ℂ) := by
    funext η
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply]
    push_cast
    ring
  have hHc : ContDiffAt ℝ 2 (fun η => ((H (η, η) : ℝ) : ℂ)) z₀ :=
    ((Complex.ofRealCLM.contDiff.contDiffAt).comp z₀ hHd).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hLc : ContDiffAt ℝ 2 (fun η => ((Real.log ‖b η‖ : ℝ) : ℂ)) z₀ :=
    ((Complex.ofRealCLM.contDiff.contDiffAt).comp z₀ hLb).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hneg := localEuclideanLaplacian_comp_clm (-(ContinuousLinearMap.id ℝ ℂ)) hHc
  simp only [Function.comp_def] at hneg
  have hnegC : ContDiffAt ℝ 2
      (fun η => (-(ContinuousLinearMap.id ℝ ℂ)) ((H (η, η) : ℝ) : ℂ)) z₀ :=
    (-(ContinuousLinearMap.id ℝ ℂ)).contDiff.contDiffAt.comp z₀ hHc
  -- Σ |ω_a|² = g A
  let bON := stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
  have hg : (gAn : ℝ) ≠ 0 := by
    have := complexFibreAnalyticGenus_pos_of_basePointFree C₀ σ hSmooth hbpf
    exact_mod_cast this.ne'
  have hS : (∑ a, Complex.normSq ((bON a).val i z₀)) =
      (gAn : ℝ) * complexFibreArakelovAreaWeight C₀ σ hSmooth i z₀ := by
    rw [complexFibreArakelovAreaWeight_eq_basis C₀ σ hSmooth P bON i z₀, ← mul_assoc,
      mul_inv_cancel₀ hg, one_mul]
  rw [hfun, arakelovLaplacian_add hLc hnegC, hneg, arakelovLaplacian_ofReal_log_norm hba hb0,
    arakelovGreenRegularPart_laplacian_diagonal C σ hSmooth P Aar hConnected hBerg hR bON hxN,
    arakelovArakelovArea_real_univ C σ hSmooth P hbpf, hS]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
    complexFibreArakelovAreaDensity_weight]
  push_cast
  ring

/-- A function on `X_σ` whose pullback by `z_x⁻¹` is eventually a smooth `F` is smooth at `x`. -/
theorem arakelovContMDiffAt_of_chart (f : Pt → ℂ) (x : Pt) (F : ℂ → ℂ)
    (hF : ContDiffAt ℝ ∞ F (arakelovOmegaChart C σ hSmooth x x))
    (hev : f ∘ (arakelovOmegaChart C σ hSmooth x).symm =ᶠ[𝓝 (arakelovOmegaChart C σ hSmooth x x)] F) :
    letI := complexFibreChartedSpace C₀ σ hSmooth
    ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f x := by
  letI := complexFibreChartedSpace C₀ σ hSmooth
  let φ := arakelovOmegaChart C σ hSmooth x
  have hxs : x ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ x)
  have hcont : ContinuousAt f x := by
    have hφ : ContinuousAt φ x := φ.continuousAt hxs
    have hFc : ContinuousAt (F ∘ φ) x := hF.continuousAt.comp hφ
    refine hFc.congr ?_
    filter_upwards [φ.open_source.mem_nhds hxs, hφ.eventually hev] with q hq hq'
    change F (φ q) = f q
    rw [← hq']
    change f (φ.symm (φ q)) = f q
    rw [φ.left_inv hq]
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hcont, ?_⟩
  change ContDiffWithinAt ℝ ∞ (f ∘ (complexFibreGlobalChartAt C₀ σ hSmooth x).symm)
    (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C₀ σ hSmooth x) x)
  rw [Set.range_id, contDiffWithinAt_univ]
  exact hF.congr_of_eventuallyEq hev

/-- A real smooth cutoff `ρ` equal to one on an open neighbourhood `W` of the compact `K`, with
`tsupport ρ ⊆ U`. -/
theorem arakelovExists_smooth_cutoff (K U : Set Pt) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    letI := complexFibreChartedSpace C₀ σ hSmooth
    ∃ ρ : SmoothPartitionOfUnity Bool (modelWithCornersSelf ℝ ℂ) Pt Set.univ,
      tsupport (ρ true) ⊆ U ∧ ∃ W : Set Pt, IsOpen W ∧ K ⊆ W ∧ ∀ q ∈ W, ρ true q = 1 := by
  letI := complexFibreChartedSpace C₀ σ hSmooth
  let V : Bool → Opens Pt := fun i => if i then ⟨U, hU⟩ else ⟨Kᶜ, hK.isOpen_compl⟩
  have hV : (⨆ i, V i) = ⊤ := by
    apply eq_top_iff.mpr
    intro q _
    refine Opens.mem_iSup.mpr ?_
    by_cases hq : q ∈ K
    · exact ⟨true, hKU hq⟩
    · exact ⟨false, hq⟩
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C₀ σ hSmooth V hV
  refine ⟨ρ, hρ true, (tsupport (ρ false))ᶜ, (isClosed_tsupport _).isOpen_compl, ?_, ?_⟩
  · intro q hq hq'
    exact hρ false hq' hq
  · intro q hq
    have h1 := ρ.sum_eq_one (Set.mem_univ q)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
    have h0 : ρ false q = 0 := image_eq_zero_of_notMem_tsupport hq
    rw [h0, add_zero] at h1
    exact h1

/-- **M4, d6 form.** For `A = μ_Ar` (conditional on `hbpf` and the named Props
`ArakelovGreenDiagonalRegularization`, `ArakelovGreenBergmanIdentity`,
`ArakelovOmegaFrameChartCompatible`), every frame `dz_c` of the residue metric on `ω` has
`c₁ = (2g - 2) μ_Ar` on its domain, `g = dim H⁰(X_σ, Ω¹)`. -/
theorem arakelovOmegaResidueMetric_framed_admissibleOfDegree
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P Aar hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P Aar hConnected)
    (hB : ArakelovOmegaFrameChartCompatible C σ hSmooth) :
    ((ArakelovOmegaMetric.residueMetric C σ hSmooth P Aar hConnected).framed
        C σ hSmooth P Aar hConnected).AdmissibleOfDegree P Aar
      ((2 * (gAn : ℝ) - 2) * Measure.real μAr univ) := by
  intro c φ hφ0
  have hφ : tsupport φ.val ⊆ {q : Pt | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c} := hφ0
  haveI : Nonempty Pt := ⟨c⟩
  letI := complexFibreChartedSpace C₀ σ hSmooth
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C₀ σ
  set M := ArakelovOmegaMetric.residueMetric C σ hSmooth P Aar hConnected
  set U : Set Pt := {q : Pt | q.val default ∈ cotangentFrameDom C₀ σ hSmooth c} with hUdef
  have hUo : IsOpen U :=
    complexRationalPoint_isOpen_preimage_open C₀ σ (cotangentFrameDom C₀ σ hSmooth c)
  change Integrable (fun q => ((M.frameLogNorm C σ hSmooth P Aar hConnected c q : ℝ) : ℂ) *
      (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth Aar φ).val q) μAr ∧
    (∫ q, ((M.frameLogNorm C σ hSmooth P Aar hConnected c q : ℝ) : ℂ) *
      (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth Aar φ).val q ∂μAr) =
      ((((2 * (gAn : ℝ) - 2) * Measure.real μAr univ) / Measure.real μAr univ : ℝ) : ℂ) *
        ∫ q, φ.val q ∂μAr
  rw [arakelovArakelovArea_real_univ C σ hSmooth P hbpf, mul_one, div_one]
  set ℓ : Pt → ℂ := fun q => ((M.frameLogNorm C σ hSmooth P Aar hConnected c q : ℝ) : ℂ) with hℓ
  -- local data at every point of `U`
  have hloc : ∀ x ∈ U, ∃ F : ℂ → ℝ, ContDiffAt ℝ ∞ F (arakelovOmegaChart C σ hSmooth x x) ∧
      ℓ ∘ (arakelovOmegaChart C σ hSmooth x).symm =ᶠ[𝓝 (arakelovOmegaChart C σ hSmooth x x)]
        (fun η => (F η : ℂ)) ∧
      localEuclideanLaplacian (fun η => (F η : ℂ)) (arakelovOmegaChart C σ hSmooth x x) =
        ((4 * Real.pi * (1 - (gAn : ℝ)) * complexFibreArakelovAreaWeight C₀ σ hSmooth
          (complexFibreCanonicalUnitFrameChart C₀ σ x) (arakelovOmegaChart C σ hSmooth x x) : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨F, hF, hev, hΔ⟩ :=
      arakelovOmegaResidue_chart_laplacian C σ hSmooth P hConnected hbpf hReg hBerg hB c x hx
    refine ⟨F, hF, ?_, hΔ⟩
    filter_upwards [hev] with η hη
    change ((M.frameLogNorm C σ hSmooth P Aar hConnected c _ : ℝ) : ℂ) = _
    exact congrArg _ hη
  have hsmooth : ∀ x ∈ U, ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ ℓ x := by
    intro x hx
    obtain ⟨F, hF, hev, -⟩ := hloc x hx
    exact arakelovContMDiffAt_of_chart C σ hSmooth ℓ x _
      ((Complex.ofRealCLM.contDiff.contDiffAt).comp _ hF) hev
  -- the cutoff
  obtain ⟨ρ, hρU, W, hWo, hKW, hW1⟩ :=
    arakelovExists_smooth_cutoff C σ hSmooth (tsupport φ.val) U (isClosed_tsupport _) hUo hφ
  let u : complexFibreSmoothScalarSubmodule C₀ σ hSmooth :=
    ⟨fun q => ρ true q • ℓ q, ρ.contMDiff_smul fun x hx => hsmooth x (hρU hx)⟩
  have hu_eq : ∀ q ∈ W, u.val q = ℓ q := by
    intro q hq
    change ρ true q • ℓ q = ℓ q
    rw [hW1 q hq, one_smul]
  have hu_re : ∀ q, (u.val q).im = 0 := by
    intro q
    change (ρ true q • ℓ q).im = 0
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hℓ]
    simp
  set LF := complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth Aar with hLF
  -- `Δ_F u = 2g - 2` on `supp φ`
  have hLu : ∀ q ∈ tsupport φ.val, (LF u).val q = ((2 * (gAn : ℝ) - 2 : ℝ) : ℂ) := by
    intro q hq
    have hqU : q ∈ U := hφ hq
    obtain ⟨F, -, hev, hΔ⟩ := hloc q hqU
    let i := complexFibreCanonicalUnitFrameChart C₀ σ q
    let ψ := arakelovOmegaChart C σ hSmooth q
    have hqs : q ∈ ψ.source := complexFibreLineFrameChart_mem_source C₀ σ hSmooth O i
    have hzt : ψ q ∈ ψ.target := ψ.map_source hqs
    have hc := complexFibreSmoothScalarFaltingsLaplacian_in_chart C₀ σ hSmooth Aar u i (ψ q) hzt
    change (LF u).val (ψ.symm (ψ q)) = _ at hc
    rw [ψ.left_inv hqs] at hc
    have hct : Tendsto ψ.symm (𝓝 (ψ q)) (𝓝 q) := by
      have h := (ψ.continuousAt_symm hzt).tendsto
      rwa [ψ.left_inv hqs] at h
    have hevu : complexFibreScalarInChart C₀ σ hSmooth u.val i.center =ᶠ[𝓝 (ψ q)]
        fun η => (F η : ℂ) := by
      filter_upwards [hct.eventually (hWo.mem_nhds (hKW hq)), hev] with η h1 h2
      change u.val (ψ.symm η) = _
      rw [hu_eq _ h1]
      exact h2
    rw [hc, arakelovLaplacian_congr hevu, hΔ]
    have hA : 0 < complexFibreArakelovAreaWeight C₀ σ hSmooth i (ψ q) :=
      complexFibreArakelovAreaWeight_pos C₀ σ hSmooth hbpf i hzt
    have hA' : (complexFibreArakelovAreaWeight C₀ σ hSmooth i (ψ q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hA.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [complexFibreArakelovAreaDensity_weight]
    push_cast
    field_simp
    ring
  -- the pointwise identities
  have hLφ0 : ∀ q, q ∉ tsupport φ.val → (LF φ).val q = 0 := fun q hq =>
    arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport φ q hq
  have hfun1 : (fun q => ℓ q * (LF φ).val q) = fun q => u.val q * (LF φ).val q := by
    funext q
    by_cases hq : q ∈ tsupport φ.val
    · rw [hu_eq q (hKW hq)]
    · rw [hLφ0 q hq, mul_zero, mul_zero]
  have hfun2 : (fun q => (LF u).val q * φ.val q) =
      fun q => ((2 * (gAn : ℝ) - 2 : ℝ) : ℂ) * φ.val q := by
    funext q
    by_cases hq : q ∈ tsupport φ.val
    · rw [hLu q hq]
    · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, mul_zero]
  have hint : Integrable (fun q => u.val q * (LF φ).val q) μAr :=
    complexFibreGlobalAreaMeasure_integrable C₀ σ hSmooth O P Aar _
      ((complexFibreSmoothScalar_continuous C₀ σ hSmooth u).mul
        (complexFibreSmoothScalar_continuous C₀ σ hSmooth _))
  change Integrable (fun q => ℓ q * (LF φ).val q) μAr ∧
    (∫ q, ℓ q * (LF φ).val q ∂μAr) = ((2 * (gAn : ℝ) - 2 : ℝ) : ℂ) * ∫ q, φ.val q ∂μAr
  rw [hfun1]
  refine ⟨hint, ?_⟩
  rw [complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C₀ σ hSmooth P Aar u φ hu_re
    (complexFibreSmoothScalarFaltingsLaplacian_im C₀ σ hSmooth Aar u hu_re), hfun2,
    integral_const_mul]

/-- **M4, d2 form: the residue metric on `ω` is admissible for `μ_Ar`**,
`c₁(ω̂_res) = (2g - 2) μ_Ar`, i.e. `OmegaAdmissible` for the d2 instance
`ArakelovOmegaMetric.residueMetric` at `A = μ_Ar`. Conditional on `hbpf` and the named Props
`ArakelovGreenDiagonalRegularization`, `ArakelovGreenBergmanIdentity`,
`ArakelovOmegaFrameChartCompatible` and `ArakelovOmegaGenusComparison`. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P Aar hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P Aar hConnected)
    (hB : ArakelovOmegaFrameChartCompatible C σ hSmooth)
    (hgenus : ArakelovOmegaGenusComparison C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P Aar hConnected).OmegaAdmissible := by
  apply ArakelovOmegaMetric.omegaAdmissible_of_framed
  have h := arakelovOmegaResidueMetric_framed_admissibleOfDegree C σ hSmooth P hConnected hbpf
    hReg hBerg hB
  unfold ArakelovOmegaGenusComparison at hgenus
  rw [hgenus]
  exact h

end ArithCoh.Faltings.RiemannRochConstruction
