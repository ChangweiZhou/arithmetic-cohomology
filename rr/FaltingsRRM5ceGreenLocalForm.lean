import FaltingsRRM5ceClose
import FaltingsArakelovAlgebraicMeromorphicCurrent

/-! # M5ce-close: the two Green Props from the local form of the Green frame log-norms

`ℓ_c = m5ceGreenFrameLogNorm … w c` is the Green log-norm of the frame `eOmega⁻¹(dz_c)` of
`O(omega_rel)` on the frame domain `U_c`; `D_w = m5ceComplexDivisor w` is `omega_rel` on `X_w`
(`Σ_p n_p Σ_{x ∈ p_w} x`) and `G` the multiplicative Green function.

* `m5ce_log_current_of_localFormOn` (one fibre): if `u` has the local form
  `u = D(y) log |Φ_y − Φ_y(y)| + H` (`H` real, smooth, harmonic) near every point of a set `S`,
  then `∫ u Δ_F φ = −Σ_x D_x φ(x)` for every smooth `φ` supported in `S` (partition of unity).
* **`ArakelovOmegaRelGreenFrameLocalForm`** (named Prop, the datum dictionary): near every
  `y ∈ U_c`, `ℓ_c = Σ_{x ≠ y} n_x log G(x,·) + D_w(y) · R + H` with `H` real smooth harmonic
  and `R` continuous at `y`, equal to `log G(y,·) − log |Φ_y − Φ_y(y)|` off `y` (the Green
  regular part). Off `supp D_w` this says `ℓ_c = log ‖1_{D_w}‖_G + log |holomorphic unit|`.
* `m5ce_greenFrame_admissibleOn`: from it, `ℓ_c` is admissible on `U_c` of degree
  `deg D_w = Σ_p n_p deg p` (`m5ceComplexDivisor_degree`), for every area density.
* **`arakelovOmegaRelGreenAdmissible_of_localForm`** (when `μ_A(X_w) = 1`, the normalisation
  built into the Prop's constant `deg · V`) and **`arakelovOmegaRelGreenContinuous_of_localForm`**.
* `arakelovOmegaLogRatioConstant_muAr_of_localForm`: M5ce-close at `μ_Ar` from the local form
  (`μ_Ar(X_w) = 1` is `arakelovArakelovArea_real_univ`).

Note: for `μ_A(X_w) ≠ 1` the literal `ArakelovOmegaRelGreenAdmissible` is not the Green
curvature (that is `deg/V`, `m5ce_greenFrame_admissibleOn`); it is only used at `μ_Ar`.
-/
/-! # CONTINUATION NOTE (for the next worker on `ArakelovOmegaRelGreenFrameLocalForm`)

Status: this file reduces `ArakelovOmegaRelGreenAdmissible` / `…Continuous` (and M5ce-close at
`μ_Ar`) to the named Prop `ArakelovOmegaRelGreenFrameLocalForm` below. The datum dictionary
needed to PROVE that Prop is being built in
* `rr/FaltingsRRM5ceGreenNegativeAway.lean` (done): negative horizontal datum off `p_σ`
  (coordinate = ideal functional, coefficient `∏_j G(x_j,q)`), and the COEFFICIENT of the whole
  recursion off the support: `m5ce_listCoef_away`:
  `coef_q(O(D)) = ∏_{p ∈ ps} (m5ceNegCoef p q)^(−d_p)`.
* `rr/FaltingsRRM5ceGreenCoordinates.lean` (done): the coordinate LAYERS:
  `m5ce_negativeCoordinate_away` (ideal functional, also vertical), `m5ce_positiveCoordinate_eq`
  (`χ₊(t) = ev(τ(χ₋⁻¹ 1, t))`), `m5ce_tensorCoordinate_tau`. For point values of pure tensor
  SECTIONS use the existing generic `TraceFramePointNorms.receiver_pointSection_tmul`,
  `pointMap_section`, `pointSection_comp` (rr/FaltingsRRHorizontalTraceFramePointTensor.lean,
  built) and `geometricComplexPointSection_smul`.

Remaining plan (item numbers as in the coordinator's request):
2a. Off support, for an arithmetic local frame `T = ⊗ T_p` of `O(D)` on an affine `U ∋ centre(y)`
    (negative factor: frame `e_p` of `I_p`; positive factor: frame `f_p` of `O(p)`), the datum
    coordinate of `T(q)` is `∏ ι(e_p)(q)^{n} · ∏ (ev(e_p ⊗ f_p)(q)/ι(e_p)(q))^{n}` by induction on
    the insertion list (`receiver_pointSection_tmul` + the two layer lemmas + `pointMap_section`
    for the ideal functional), i.e. the value at `q` of a regular function on `U`, hence (through
    `arakelovValue_eq_chartCoefficient`, rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints)
    holomorphic in the chart.
2b. The frame `eOmega⁻¹(dz_c)` is the point value of an algebraic section of `ι^* O(D)` on the
    frame domain (dz_c = point value of the cotangent frame of the complex fibre's Kähler sheaf,
    `arakelovOmegaFrameDifferential`; transport by `omegaAdjKaehlerIso` and `eOmega`); write it
    as `h · ι^*T` with `h` a regular unit on an open of `X_σ` (holomorphic).
    Then off support `ℓ_c = log |h · coord(T)| − ω_w + Σ_x D_w(x) log G(x,·)`
    (`m5ce_listCoef_away`; rearrange `∏_p ∏_j` into `Σ_x D_w(x)` using
    `RR.arakelovPrimePoints` = `primeHorizontalOrderedPoints`), and
    `arakelovChartLogNorm_harmonicExtension` gives `H`.
3.  At a support point `y ∈ p_σ` the negative coordinate is the SELECTED SUPPORT coordinate and
    the coefficient the regularized pole coefficient times the other Green factors
    (`actualRRHorizontalSupportPointGreenDatum`); show it equals the limit, i.e. supplies the
    value `R(y)` of the Green regular part in the Prop (simple zero of the local equation:
    `ArakelovComplexPointUniformizer`, rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open scoped Classical BigOperators Topology ContDiff Manifold
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### One fibre: local currents glue on a set -/

section OneFibre
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceLFTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance m5ceLFMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-- **Local currents glue on a set.** -/
theorem m5ce_log_current_of_localFormOn (u : Pt → ℝ) (D : Pt →₀ ℤ) (S : Set Pt)
    (h : ∀ y ∈ S, ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧
      W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
      (∀ x ∈ D.support, x ∈ W → x = y) ∧
      ∃ H : Sm, (∀ q, (H.val q).im = 0) ∧ (∀ q ∈ W, (LF H).val q = 0) ∧
        ∀ q ∈ W, q ≠ y → u q = (D y : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
          arakelovGreenPoleChart C σ hSmooth y y‖ + (H.val q).re)
    (φ : Sm) (hφS : tsupport φ.val ⊆ S) :
    Integrable (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) μ ∧
      (∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * φ.val x) := by
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  have hloc : ∀ y : Pt, ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧ ∀ ψ : Sm, tsupport ψ.val ⊆ W →
      tsupport ψ.val ⊆ tsupport φ.val →
        Integrable (fun q => ((u q : ℝ) : ℂ) * (LF ψ).val q) μ ∧
        (∫ q, ((u q : ℝ) : ℂ) * (LF ψ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * ψ.val x) := by
    intro y
    by_cases hy : y ∈ tsupport φ.val
    · obtain ⟨W, hWo, hyW, hWs, hWD, H, hH, hHW, hu⟩ := h y (hφS hy)
      exact ⟨W, hWo, hyW, fun ψ hψ _ =>
        (RR.arakelovLog_localCurrent C σ hSmooth P A u D y W hWs hWD H hH hHW hu).2 ψ hψ⟩
    · refine ⟨(tsupport φ.val)ᶜ, (isClosed_tsupport _).isOpen_compl, hy, fun ψ hψ hψφ => ?_⟩
      have hz : ∀ q, q ∉ tsupport ψ.val := fun q hq => hψ hq (hψφ hq)
      have hfun : (fun q => ((u q : ℝ) : ℂ) * (LF ψ).val q) = fun _ => 0 := by
        funext q
        rw [arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport (A := A) ψ q (hz q), mul_zero]
      have hψ0 : ∀ q, ψ.val q = 0 := fun q => image_eq_zero_of_notMem_tsupport (hz q)
      rw [hfun]
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp [Finsupp.sum, hψ0]
  choose W hWo hyW hloc using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hyW y⟩)
  let U : t → Opens Pt := fun i => ⟨W i.1, hWo i.1⟩
  have hU : (⨆ i, U i) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨y, hy, hq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hq⟩
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C σ hSmooth U hU
  have hsum : ∀ x, ∑ i : t, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ x)
  let φi : t → Sm := fun i => RR.arakelovSmoothRealMul C σ hSmooth (ρ i) (ρ i).contMDiff φ
  have hφi_val : ∀ i x, (φi i).val x = (ρ i x : ℂ) * φ.val x := fun _ _ => rfl
  have hφi_supp : ∀ i, tsupport (φi i).val ⊆ W i.1 := by
    intro i
    have hsub : tsupport (fun x => ((ρ i x : ℝ) : ℂ)) ⊆ tsupport (ρ i) :=
      closure_mono (fun x hx h => hx (by simp [h]))
    change tsupport (fun x => ((ρ i x : ℝ) : ℂ) * φ.val x) ⊆ W i.1
    exact (tsupport_mul_subset_left.trans hsub).trans (hρ i)
  have hφi_suppφ : ∀ i, tsupport (φi i).val ⊆ tsupport φ.val := fun i => by
    change tsupport (fun x => ((ρ i x : ℝ) : ℂ) * φ.val x) ⊆ _
    exact tsupport_mul_subset_right
  have hφ_sum : φ = ∑ i : t, φi i := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [hφi_val, ← Finset.sum_mul]
    push_cast [← Complex.ofReal_sum, hsum x]
    simp
  let LFh : Sm →+ Sm :=
    { toFun := LF
      map_zero' := by
        have h0 := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A 0 0
        rw [add_zero] at h0
        exact (left_eq_add.mp h0)
      map_add' := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A }
  have hLF_sum : ∀ q, (LF φ).val q = ∑ i : t, (LF (φi i)).val q := by
    intro q
    conv_lhs => rw [hφ_sum]
    change (LFh (∑ i : t, φi i)).val q = _
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hi := fun i : t => hloc i.1 (φi i) (hφi_supp i) (hφi_suppφ i)
  have hfun : (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) =
      fun q => ∑ i : t, ((u q : ℝ) : ℂ) * (LF (φi i)).val q := by
    funext q
    rw [hLF_sum q, Finset.mul_sum]
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun i _ => (hi i).1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (hi i).1]
  simp only [fun i => (hi i).2]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hφi_val, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, hsum x, Complex.ofReal_one, one_mul]

end OneFibre

/-! ### The M5ce data -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceLFTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceLFMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

/-- `omega_rel` on `X_w`: `Σ_p n_p Σ_{x ∈ p_w} x`. -/
def m5ceComplexDivisor (w : InfinitePlace K) : ComplexRationalPoint C₀ w.embedding →₀ ℤ :=
  ∑ p ∈ omega_rel.1.support, omega_rel.1 p •
    ((RR.arakelovPrimePoints C₀ hregular hdim p w).map fun x => Finsupp.single x (1 : ℤ)).sum

/-- `deg D_w = Σ_p n_p deg p`. -/
theorem m5ceComplexDivisor_degree (w : InfinitePlace K) :
    arakelovDivisorDegree (m5ceComplexDivisor C hregular hdim omega_rel w) =
      ∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) * RR.primeGenericDegree C₀ hregular hdim p := by
  let φ : (ComplexRationalPoint C₀ w.embedding →₀ ℤ) →+ ℝ := AddMonoidHom.mk'
    (fun D => arakelovDivisorDegree D) (fun a b => by
      change Finsupp.sum (a + b) (fun _ n => (n : ℝ)) =
        Finsupp.sum a (fun _ n => (n : ℝ)) + Finsupp.sum b (fun _ n => (n : ℝ))
      rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring)
  have hsingle : ∀ x, φ (Finsupp.single x 1) = 1 := fun x => by
    change arakelovDivisorDegree (Finsupp.single x (1 : ℤ)) = 1
    unfold arakelovDivisorDegree
    rw [Finsupp.sum_single_index] <;> simp
  change φ _ = _
  unfold m5ceComplexDivisor
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, zsmul_eq_mul, map_list_sum, List.map_map]
  congr 1
  have hl : ((RR.arakelovPrimePoints C₀ hregular hdim q w).map (φ ∘ fun x =>
      Finsupp.single x (1 : ℤ))).sum = ((RR.arakelovPrimePoints C₀ hregular hdim q w).length : ℝ) := by
    simp only [Function.comp_def, hsingle, List.map_const', List.sum_replicate, nsmul_eq_mul,
      mul_one]
  rw [hl]
  by_cases hqh : ((C.toProjectiveFlatRelativeCurve).f q.1).asIdeal = ⊥
  · exact RR.arakelovPrimePoints_length C₀ hregular hdim q hqh w
  · rw [RR.primeGenericDegree_vertical C₀ hregular hdim q hqh]
    simp [RR.arakelovPrimePoints, dif_neg hqh]

/-- **Named Prop (the datum dictionary for `O(omega_rel)`): local form of the Green frame
log-norms.** Near every `y ∈ U_c`, `ℓ_c = Σ_{x ≠ y} n_x log G(x,·) + D_w(y) · R + H` with `H`
real, smooth and `Δ_F`-harmonic, and `R` continuous at `y` and equal to the Green regular part
`log G(y,·) − log |Φ_y − Φ_y(y)|` off `y`; no other point of `supp D_w` is nearby. -/
def ArakelovOmegaRelGreenFrameLocalForm : Prop :=
  ∀ (w : InfinitePlace K) (c y : ComplexRationalPoint C₀ w.embedding),
    y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c →
    ∃ W : Set (ComplexRationalPoint C₀ w.embedding), IsOpen W ∧ y ∈ W ∧
      W ⊆ {q | q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c} ∧
      W ⊆ (arakelovGreenPoleChart C₀ w.embedding hSmooth y).source ∧
      (∀ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support, x ∈ W → x = y) ∧
      ∃ (H : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth)
        (R : ComplexRationalPoint C₀ w.embedding → ℝ),
        (∀ q, (H.val q).im = 0) ∧
        (∀ q ∈ W, (complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w) H).val q
          = 0) ∧
        ContinuousAt R y ∧
        (∀ q ∈ W, q ≠ y → R q = Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth
            (P w) (A w) (hConnected w) y q) -
          Real.log ‖arakelovGreenPoleChart C₀ w.embedding hSmooth y q -
            arakelovGreenPoleChart C₀ w.embedding hSmooth y y‖) ∧
        ∀ q ∈ W, m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q =
          (∑ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support.erase y,
            (m5ceComplexDivisor C hregular hdim omega_rel w x : ℝ) *
              Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
                (hConnected w) x q)) +
          (m5ceComplexDivisor C hregular hdim omega_rel w y : ℝ) * R q + (H.val q).re

/-- `log ‖1_D‖ = Σ_{x ≠ y} n_x log G(x,·) + n_y log G(y,·)`. -/
theorem m5ce_greenLogNorm_split (w : InfinitePlace K)
    (D : ComplexRationalPoint C₀ w.embedding →₀ ℤ) (y q : ComplexRationalPoint C₀ w.embedding) :
    arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w) D q =
      (∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (complexFibreMultiplicativeGreen C₀
        w.embedding hSmooth (P w) (A w) (hConnected w) x q)) +
      (D y : ℝ) * Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
        (hConnected w) y q) := by
  unfold arakelovGreenLogNorm
  rw [Finsupp.sum]
  by_cases hy : y ∈ D.support
  · rw [Finset.sum_erase_add _ _ hy]
  · rw [Finset.erase_eq_of_notMem hy, Finsupp.notMem_support_iff.mp hy, Int.cast_zero, zero_mul,
      add_zero]

variable {C hregular hdim hSmooth P A hConnected omega_rel eOmega}

/-- **Admissibility of the Green frame log-norms, degree `deg D_w`** (any area density). -/
theorem m5ce_greenFrame_admissibleOn
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding) :
    ArakelovAdmissibleOn C₀ w.embedding hSmooth (P w) (A w)
      {q : ComplexRationalPoint C₀ w.embedding |
        q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c}
      (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c)
      (arakelovDivisorDegree (m5ceComplexDivisor C hregular hdim omega_rel w)) := by
  intro φ hφ
  set D := m5ceComplexDivisor C hregular hdim omega_rel w
  set ℓ := m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c
  set gL := arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w) D
  set LF := complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w)
  let u : ComplexRationalPoint C₀ w.embedding → ℝ := fun q => ℓ q - gL q
  have hloc : ∀ y ∈ {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c},
      ∃ W : Set (ComplexRationalPoint C₀ w.embedding), IsOpen W ∧ y ∈ W ∧
        W ⊆ (arakelovGreenPoleChart C₀ w.embedding hSmooth y).source ∧
        (∀ x ∈ (-D).support, x ∈ W → x = y) ∧
        ∃ H : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth,
          (∀ q, (H.val q).im = 0) ∧ (∀ q ∈ W, (LF H).val q = 0) ∧
          ∀ q ∈ W, q ≠ y → u q = ((-D) y : ℝ) *
            Real.log ‖arakelovGreenPoleChart C₀ w.embedding hSmooth y q -
              arakelovGreenPoleChart C₀ w.embedding hSmooth y y‖ + (H.val q).re := by
    intro y hy
    obtain ⟨W, hWo, hyW, -, hWs, hWD, H, R, hH, hHW, -, hR, hℓ⟩ := hL w c y hy
    refine ⟨W, hWo, hyW, hWs, fun x hx => hWD x (by simpa using hx), H, hH, hHW, ?_⟩
    intro q hq hqy
    change ℓ q - gL q = _
    rw [show ℓ q = _ from hℓ q hq,
      show gL q = _ from m5ce_greenLogNorm_split C hSmooth P A hConnected w D y q,
      hR q hq hqy, Finsupp.neg_apply, Int.cast_neg]
    ring
  obtain ⟨hiu, heu⟩ := m5ce_log_current_of_localFormOn C₀ w.embedding hSmooth (P w) (A w) u (-D) _
    hloc φ hφ
  obtain ⟨hiG, heG⟩ := arakelovGreenLogNorm_current C₀ w.embedding hSmooth (P w) (A w)
    (hConnected w) D φ
  have hfun : (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q) =
      fun q => ((u q : ℝ) : ℂ) * (LF φ).val q + ((gL q : ℝ) : ℂ) * (LF φ).val q := by
    funext q
    change ((ℓ q : ℝ) : ℂ) * _ = (((ℓ q - gL q : ℝ)) : ℂ) * _ + _
    push_cast
    ring
  rw [hfun]
  refine ⟨hiu.add hiG, ?_⟩
  rw [integral_add hiu hiG, heu, heG, Finsupp.sum_neg_index (fun _ => by simp)]
  simp only [Int.cast_neg, neg_mul]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_neg_distrib]
  ring

/-- **`ArakelovOmegaRelGreenAdmissible` from the local form**, when every (nonempty) `X_w`
has `μ_A(X_w) = 1`. -/
theorem arakelovOmegaRelGreenAdmissible_of_localForm
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hV : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint C₀ w.embedding) →
      Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ = 1) :
    ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega := by
  intro w c
  by_cases hne : Nonempty (ComplexRationalPoint C₀ w.embedding)
  · have h := m5ce_greenFrame_admissibleOn hL w c
    rw [m5ceComplexDivisor_degree] at h
    rw [hV w hne, mul_one]
    exact h
  · haveI : IsEmpty (ComplexRationalPoint C₀ w.embedding) := not_nonempty_iff.mp hne
    intro φ _
    have hμ : complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w) = 0 := Measure.eq_zero_of_isEmpty _
    rw [hμ]
    simp

/-- **`ArakelovOmegaRelGreenContinuous` from the local form.** -/
theorem arakelovOmegaRelGreenContinuous_of_localForm
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega) :
    ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega := by
  intro w c y hy
  obtain ⟨W, hWo, hyW, -, -, -, H, R, -, -, hRc, -, hℓ⟩ := hL w c y hy
  set D := m5ceComplexDivisor C hregular hdim omega_rel w
  set G := complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
  refine ContinuousAt.continuousWithinAt ?_
  have hF : ContinuousAt (fun q => (∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) +
      (D y : ℝ) * R q + (H.val q).re) y := by
    have hs : ContinuousAt (fun q => ∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) y := by
      refine tendsto_finset_sum _ fun x hx => ?_
      have hxy : y ≠ x := fun h => (Finset.mem_erase.mp hx).1 h.symm
      exact continuousAt_const.mul ((complexFibreMultiplicativeGreen_continuous C₀ w.embedding
        hSmooth (P w) (A w) (hConnected w) x).continuousAt.log (complexFibreMultiplicativeGreen_pos
          C₀ w.embedding hSmooth (P w) (A w) (hConnected w) x y hxy).ne')
    exact (hs.add (continuousAt_const.mul hRc)).add
      (Complex.continuous_re.comp
        (complexFibreSmoothScalar_continuous C₀ w.embedding hSmooth H)).continuousAt
  refine hF.congr ?_
  filter_upwards [hWo.mem_nhds hyW] with q hq
  exact (hℓ q hq).symm

/-- **M5ce-close at `μ_Ar` from the local form** of the Green frame log-norms (the conditions of
`arakelovOmegaLogRatioConstant_muAr` other than the two Green Props). -/
theorem arakelovOmegaLogRatioConstant_muAr_of_localForm
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth)
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega) :=
  arakelovOmegaLogRatioConstant_muAr C hregular hdim hSmooth P omega_rel eOmega hGI hg hBerg hGaga
    (arakelovOmegaRelGreenAdmissible_of_localForm hL fun w hne =>
      arakelovArakelovArea_real_univ C w.embedding hSmooth (P w)
        (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C₀ w.embedding hSmooth hGI (hg w)))
    (arakelovOmegaRelGreenContinuous_of_localForm hL)

end ArithCoh.Faltings.RiemannRochConstruction
