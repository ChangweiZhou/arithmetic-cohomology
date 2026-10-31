import FaltingsArakelovAdmissibleOmegaResidue
import RequestProject.Archimedean.ComplexFibreGreenReciprocity
import RequestProject.Archimedean.ComplexFibreGlobalCutoffNegLogSmoothGerm

/-! # M4 (G05), part 2: Laplacians of the diagonal regularization

For diagonal-regularization data `(N, H)` in the canonical chart at `x`
(`ArakelovGreenRegularPartOn`, rr/FaltingsArakelovAdmissibleOmegaResidue.lean), with
`A = A.weight i` the area coefficient in that chart and `V = μ_A(X_σ)`:

* `arakelovGreenLog_chart_laplacian`: `Δ_E log G(q, z_x⁻¹ ·) = -2π A / V` off the pole
  (from the HEAD germ Laplacian `complexFibreNormalizedLogPotential_smooth_germ_laplacian`);
* `arakelovGreenRegularPart_symm`: `H(z, w) = H(w, z)` (HEAD reciprocity);
* `arakelovGreenRegularPart_laplacian₂`, `_laplacian₁`: `Δ_w H = Δ_z H = -2π A / V` on `N × N`
  (off the diagonal from the Green equation, on it by continuity);
* `arakelovGreenRegularPart_laplacian_diagonal`: given the Bergman identity,
  `Δ_E H(η, η) = -4π A / V + 4π Σ_a |ω_a|²`.

All statements are proved; the only hypotheses are the data `(N, H)` and, for the last one, the
named Prop `ArakelovGreenBergmanIdentity`.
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

local instance arakelovOmegaLapPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaLapPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

local instance arakelovOmegaLapPointT2 :
    T2Space (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPoint_t2Space C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected
local notation "VA" => Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve
  σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- **The Green equation in a chart**: off the pole, `Δ_E log G(q, z_x⁻¹ w) = -2π A(w) / V`. -/
theorem arakelovGreenLog_chart_laplacian (x q : Pt) {w₀ : ℂ}
    (hw₀ : w₀ ∈ (arakelovOmegaChart C σ hSmooth x).target)
    (hne : (arakelovOmegaChart C σ hSmooth x).symm w₀ ≠ q) :
    localEuclideanLaplacian
        (fun w => ((Real.log (GA q ((arakelovOmegaChart C σ hSmooth x).symm w)) : ℝ) : ℂ)) w₀ =
      ((-(2 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) w₀ / VA) : ℝ) : ℂ) := by
  let i := complexFibreCanonicalUnitFrameChart C₀ σ x
  let φ := arakelovOmegaChart C σ hSmooth x
  set y := φ.symm w₀ with hy
  obtain ⟨t, ht⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C₀ σ hSmooth q y hne
  let R := complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q
  let s := t + R
  have hs : complexFibreNormalizedLogPotential C₀ σ hSmooth P A hConnected q =ᶠ[𝓝 y] s.val := by
    filter_upwards [ht] with y' hy'
    change complexFibreGlobalCutoffNegLog C₀ σ hSmooth q y' + R.val y' = t.val y' + R.val y'
    rw [hy']
  have hΔ := complexFibreNormalizedLogPotential_smooth_germ_laplacian C₀ σ hSmooth A P hConnected
    q y hne s hs
  have hc := complexFibreSmoothScalarFaltingsLaplacian_in_chart C₀ σ hSmooth A s i w₀ hw₀
  change (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A s).val y = _ at hc
  rw [hΔ] at hc
  set f := complexFibreScalarInChart C₀ σ hSmooth s.val i.center with hf
  have hApos : 0 < A.weight i w₀ := A.positive i _ hw₀
  have hfΔ : localEuclideanLaplacian f w₀ = ((2 * Real.pi * A.weight i w₀ / VA : ℝ) : ℂ) := by
    have hA : (A.weight i w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero hπ) hA
    have hc2 : ((VA⁻¹ : ℝ) : ℂ) = (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ))⁻¹ *
        localEuclideanLaplacian f w₀ := by
      rw [neg_mul] at hc
      exact neg_injective hc
    have hc' : localEuclideanLaplacian f w₀ =
        (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ)) * ((VA⁻¹ : ℝ) : ℂ) := by
      rw [hc2, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    rw [hc']
    push_cast
    ring
  have hfC : ContDiffAt ℝ 2 f w₀ :=
    (complexFibreScalarInChart_contDiffAt C₀ σ hSmooth s.val i.center w₀ s.property hw₀.1).of_le
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  -- `log G(q, ·) = -Re s` near `w₀`
  have hct : ContinuousAt φ.symm w₀ := φ.continuousAt_symm hw₀
  have hne' : ∀ᶠ w in 𝓝 w₀, φ.symm w ≠ q := hct.eventually_ne hne
  have hev : (fun w => ((Real.log (GA q (φ.symm w)) : ℝ) : ℂ)) =ᶠ[𝓝 w₀]
      fun w => (scalarRealProjection.comp (-(ContinuousLinearMap.id ℝ ℂ))) (f w) := by
    filter_upwards [hne', hct.eventually hs] with w h1 h2
    rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ h1,
      Real.log_exp]
    change _ = scalarRealProjection (-(s.val (φ.symm w)))
    rw [← h2, scalarRealProjection_apply, Complex.neg_re, Complex.ofReal_neg]
  have hL := localEuclideanLaplacian_comp_clm
    (scalarRealProjection.comp (-(ContinuousLinearMap.id ℝ ℂ))) hfC
  simp only [Function.comp_def] at hL
  rw [arakelovLaplacian_congr hev, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
    scalarRealProjection_apply, hfΔ, Complex.neg_re, Complex.ofReal_re]

variable {C σ hSmooth P A hConnected}

/-- `H` is symmetric (reciprocity of `G`). -/
theorem arakelovGreenRegularPart_symm {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) : H (z, w) = H (w, z) := by
  by_cases hzw : z = w
  · rw [hzw]
  · have h1 := hR.2.2.2 z hz w hw hzw
    have h2 := hR.2.2.2 w hw z hz (Ne.symm hzw)
    rw [complexFibreMultiplicativeGreen_reciprocity, norm_sub_rev] at h1
    linarith

theorem arakelovLeInfty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

theorem arakelovGreenRegularPart_contDiffAt {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    ContDiffAt ℝ ∞ (fun p => (H p : ℂ)) (z, w) :=
  (Complex.ofRealCLM.contDiff.contDiffAt).comp _
    (hR.2.2.1.contDiffAt (prod_mem_nhds (hR.1.mem_nhds hz) (hR.1.mem_nhds hw)))

/-- The second-slot Hessian trace of `H` is continuous on `N × N`. -/
theorem arakelovGreenRegularPart_slot₂_continuousAt {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    ContinuousAt (fun η => fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ))) (z, η) (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ))) (z, η) (0, Complex.I) (0, Complex.I)) w := by
  have hC := arakelovGreenRegularPart_contDiffAt hR hz hw
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ)))) (z, w) :=
    (hC.fderiv_right (m := 1) (by exact_mod_cast arakelovLeInfty 2)).fderiv_right (m := 0) (by simp)
  have hc : ContinuousAt (fun η : ℂ => fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ))) (z, η)) w :=
    h2.continuousAt.comp ((continuous_const.prodMk continuous_id).continuousAt (x := w))
  exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)

variable (C σ hSmooth P A hConnected) in
/-- **`Δ_w H(z, w) = -2π A(w) / V`** on `N × N`. -/
theorem arakelovGreenRegularPart_laplacian₂ {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    localEuclideanLaplacian (fun η => (H (z, η) : ℂ)) w =
      ((-(2 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) w / VA) : ℝ) : ℂ) := by
  let φ := arakelovOmegaChart C σ hSmooth x
  let i := complexFibreCanonicalUnitFrameChart C₀ σ x
  obtain ⟨hNo, hNt, hH, hrel⟩ := hR
  -- off the diagonal
  have hoff : ∀ w' ∈ N, w' ≠ z → localEuclideanLaplacian (fun η => (H (z, η) : ℂ)) w' =
      ((-(2 * Real.pi * A.weight i w' / VA) : ℝ) : ℂ) := by
    intro w' hw' hw'z
    have hne : φ.symm w' ≠ φ.symm z := fun h => hw'z (φ.symm.injOn (hNt hw') (hNt hz) h)
    have hG := arakelovGreenLog_chart_laplacian C σ hSmooth P A hConnected x (φ.symm z)
      (hNt hw') hne
    have hHC : ContDiffAt ℝ 2 (fun η => (H (z, η) : ℂ)) w' :=
      ((arakelovGreenRegularPart_contDiffAt ⟨hNo, hNt, hH, hrel⟩ hz hw').comp w'
        ((contDiff_const.prodMk contDiff_id).contDiffAt)).of_le (by exact_mod_cast arakelovLeInfty 2)
    have hb : AnalyticAt ℂ (fun η : ℂ => η - z) w' := analyticAt_id.sub analyticAt_const
    have hbz : w' - z ≠ 0 := sub_ne_zero.mpr hw'z
    have hLC : ContDiffAt ℝ 2 (fun η => ((Real.log ‖η - z‖ : ℝ) : ℂ)) w' :=
      ((Complex.ofRealCLM.contDiff.contDiffAt).comp w'
        (arakelovContDiffAt_log_norm hb hbz)).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
    have hev : (fun w => ((Real.log (GA (φ.symm z) (φ.symm w)) : ℝ) : ℂ)) =ᶠ[𝓝 w']
        fun η => (H (z, η) : ℂ) + ((Real.log ‖η - z‖ : ℝ) : ℂ) := by
      filter_upwards [hNo.mem_nhds hw', isOpen_ne.mem_nhds hw'z] with η h1 h2
      rw [hrel z hz η h1 (Ne.symm h2)]
      push_cast
      ring
    rw [arakelovLaplacian_congr hev, arakelovLaplacian_add hHC hLC,
      arakelovLaplacian_ofReal_log_norm hb hbz, add_zero] at hG
    exact hG
  by_cases hwz : w ≠ z
  · exact hoff w hw hwz
  · push_neg at hwz
    subst hwz
    -- on the diagonal, by continuity
    have hslot : ∀ η ∈ N, localEuclideanLaplacian (fun η' => (H (w, η') : ℂ)) η =
        fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ))) (w, η) (0, 1) (0, 1) +
          fderiv ℝ (fderiv ℝ (fun p => (H p : ℂ))) (w, η) (0, Complex.I) (0, Complex.I) :=
      fun η hη => arakelovLaplacian_slot₂ _ w η
        ((arakelovGreenRegularPart_contDiffAt ⟨hNo, hNt, hH, hrel⟩ hz hη).of_le (by exact_mod_cast arakelovLeInfty 2))
    have hcL := arakelovGreenRegularPart_slot₂_continuousAt ⟨hNo, hNt, hH, hrel⟩ hz hz
    have hAc : ContinuousAt (fun η => ((-(2 * Real.pi * A.weight i η / VA) : ℝ) : ℂ)) w := by
      have hw' : ContinuousAt (A.weight i) w :=
        (A.smooth i).continuousOn.continuousAt ((complexFibreLineFrameChart C₀ σ hSmooth O i).open_target.mem_nhds (hNt hz))
      exact Complex.continuous_ofReal.continuousAt.comp
        (((continuousAt_const.mul hw').div_const _).neg)
    have h1 : Tendsto (fun η => localEuclideanLaplacian (fun η' => (H (w, η') : ℂ)) η) (𝓝[≠] w)
        (𝓝 (localEuclideanLaplacian (fun η' => (H (w, η') : ℂ)) w)) := by
      rw [hslot w hz]
      refine (hcL.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hz)] with η hη
      exact (hslot η hη).symm
    have h2 : Tendsto (fun η => localEuclideanLaplacian (fun η' => (H (w, η') : ℂ)) η) (𝓝[≠] w)
        (𝓝 (((-(2 * Real.pi * A.weight i w / VA) : ℝ) : ℂ))) := by
      refine (hAc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hz), self_mem_nhdsWithin] with η hη hηw
      exact (hoff η hη hηw).symm
    exact tendsto_nhds_unique h1 h2

variable (C σ hSmooth P A hConnected) in
/-- **`Δ_z H(z, w)` at the diagonal** equals `Δ_w H`, by symmetry. -/
theorem arakelovGreenRegularPart_laplacian₁ {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {z : ℂ} (hz : z ∈ N) :
    localEuclideanLaplacian (fun η => (H (η, z) : ℂ)) z =
      ((-(2 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) z / VA) : ℝ) : ℂ) := by
  have hev : (fun η => (H (η, z) : ℂ)) =ᶠ[𝓝 z] fun η => (H (z, η) : ℂ) := by
    filter_upwards [hR.1.mem_nhds hz] with η hη
    rw [arakelovGreenRegularPart_symm hR hη hz]
  rw [arakelovLaplacian_congr hev]
  exact arakelovGreenRegularPart_laplacian₂ C σ hSmooth P A hConnected hR hz hz

variable (C σ hSmooth P A hConnected) in
/-- **The diagonal Laplacian** (conditional on the named Prop `ArakelovGreenBergmanIdentity`):
`Δ_E H(η, η) = -4π A / V + 4π Σ_a |ω_a|²`. -/
theorem arakelovGreenRegularPart_laplacian_diagonal
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P A hConnected)
    {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H)
    {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P))
    {z : ℂ} (hz : z ∈ N) :
    localEuclideanLaplacian (fun η => (H (η, η) : ℂ)) z =
      ((-(4 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) z / VA) +
        4 * Real.pi * ∑ a, Complex.normSq
          ((b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) z) : ℝ) : ℂ) := by
  have hC := arakelovGreenRegularPart_contDiffAt hR hz hz
  have hHr : ContDiffAt ℝ 2 H (z, z) :=
    (hR.2.2.1.contDiffAt (prod_mem_nhds (hR.1.mem_nhds hz) (hR.1.mem_nhds hz))).of_le (by exact_mod_cast arakelovLeInfty 2)
  rw [arakelovLaplacian_diagonal _ z (hC.of_le (by exact_mod_cast arakelovLeInfty 2)),
    arakelovGreenRegularPart_laplacian₁ C σ hSmooth P A hConnected hR hz,
    arakelovGreenRegularPart_laplacian₂ C σ hSmooth P A hConnected hR hz hz,
    arakelovMixedWirtinger_ofReal_re hHr, hBerg x N H hR b z hz z hz]
  have hsum : (∑ a, (b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) z *
      star ((b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) z)) =
      ((∑ a, Complex.normSq ((b a).val (complexFibreCanonicalUnitFrameChart C₀ σ x) z) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast
  ring

end ArithCoh.Faltings.RiemannRochConstruction
