import FaltingsArakelovAlgebraicMeromorphicDim
import FaltingsArakelovAdmissiblePoincareLelong

/-! # M5b-close, part 5: Poincaré–Lelong for `log |f|` from its local form

Single fibre, any smooth area density `A`, `Φ_y` the canonical chart at `y`
(`arakelovGreenPoleChart`).

* `arakelovChartLog_mul_smooth_integrable`: `log |Φ_y − Φ_y(y)| · t ∈ L¹(μ_A)` for every smooth `t`
  supported in the chart.
* **Local integration by parts against a harmonic function**
  (`arakelovHarmonic_test_integral_zero`): if `H` is a real smooth scalar with `Δ_F H = 0` on an
  open `W` and `supp φ ⊆ W`, then `∫ H · Δ_F φ dμ_A = 0` (global Green identity
  `complexFibreSmoothScalarFaltingsLaplacian_real_bilinear`, with no cutoff needed).
* `ArakelovLogLocalForm u D`: near every `y`, `u = D(y) log |Φ_y − Φ_y(y)| + H` with `H` real,
  smooth and `Δ_F`-harmonic near `y`, and no other point of `supp D` nearby.
* `arakelovLog_localCurrent`: on such a neighbourhood, `∫ u Δ_F φ = −D(y) φ(y)` (chart
  Poincaré–Lelong `arakelovChartLogPoincareLelong_holds` plus the local integration by parts).
* **`arakelovLog_current_of_localForm`** (partition of unity): `u ∈ L¹(μ_A)` and
  `∫ u Δ_F φ dμ_A = −Σ_x D_x φ(x)` for every smooth `φ`.
* **`arakelovPrincipalLogAbsCurrent_of_localForm`**: `ArakelovPrincipalLogAbsCurrent` from the
  named Prop `ArakelovPrincipalLogAbsLocalForm` (the local form of `log |f|_w`).

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology ContDiff Manifold

namespace ArithCoh.Faltings.RR

section OnePlace
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovCurTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovCurMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovCurBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-- `log |Φ_y − Φ_y(y)| · t` is integrable for a smooth `t` supported in the chart. -/
theorem arakelovChartLog_mul_smooth_integrable (y : Pt) (t : Sm)
    (ht : tsupport t.val ⊆ (arakelovGreenPoleChart C σ hSmooth y).source) :
    Integrable (fun q => ((Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
      arakelovGreenPoleChart C σ hSmooth y y‖ : ℝ) : ℂ) * t.val q) μ := by
  let j := complexFibreCanonicalUnitFrameChart C σ y
  let Φ := complexFibreLineFrameChart C σ hSmooth O j
  change tsupport t.val ⊆ Φ.source at ht
  change Integrable (fun q => ((Real.log ‖Φ q - Φ y‖ : ℝ) : ℂ) * t.val q) μ
  set a := Φ y
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  letI : T2Space Pt := complexRationalPoint_t2Space C σ
  have hKc : IsCompact (tsupport t.val) := (isClosed_tsupport _).isCompact
  set S := Φ '' tsupport t.val with hSdef
  have hS : IsCompact S := hKc.image_of_continuousOn (Φ.continuousOn.mono ht)
  have hSt : S ⊆ Φ.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact Φ.map_source (ht hq)
  let g : ℂ → ℂ := S.indicator (fun z => ((Real.log ‖z - a‖ : ℝ) : ℂ))
  have hlogm : Measurable (fun z : ℂ => ((Real.log ‖z - a‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.sub_const a).norm)
  have hgm : Measurable g := hlogm.indicator hS.isClosed.measurableSet
  have hgi : Integrable g := by
    have hlog : IntegrableOn (fun z : ℂ => ((Real.log ‖z - a‖ : ℝ) : ℂ)) S :=
      (chartLogNormAt_locallyIntegrable a).integrableOn_isCompact hS
    exact hlog.integrable_indicator hS.isClosed.measurableSet
  have hgzero : ∀ z, z ∉ S → g z = 0 := fun z hz => Set.indicator_of_notMem hz _
  have h := (complexFibreBorelChartExtension_smooth_test_pairing C σ hSmooth O P A j g hgm hgi S hS
    hSt hgzero t).1
  refine h.congr (Eventually.of_forall fun q => ?_)
  dsimp only
  by_cases hq : q ∈ Φ.source
  · rw [complexFibreBorelChartExtension_apply C σ hSmooth O j g hq]
    by_cases hqs : q ∈ tsupport t.val
    · change S.indicator _ (Φ q) * t.val q = _
      rw [Set.indicator_of_mem (show Φ q ∈ S from ⟨q, hqs, rfl⟩)]
    · rw [image_eq_zero_of_notMem_tsupport hqs, mul_zero, mul_zero]
  · have hqs : q ∉ tsupport t.val := fun h => hq (ht h)
    rw [image_eq_zero_of_notMem_tsupport hqs, mul_zero, mul_zero]

/-- **Local integration by parts against a harmonic function.** -/
theorem arakelovHarmonic_test_integral_zero (H φ : Sm) (hH : ∀ q, (H.val q).im = 0)
    (W : Set Pt) (hHW : ∀ q ∈ W, (LF H).val q = 0) (hφ : tsupport φ.val ⊆ W) :
    ∫ q, H.val q * (LF φ).val q ∂μ = 0 := by
  rw [complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C σ hSmooth P A H φ hH
    (complexFibreSmoothScalarFaltingsLaplacian_im C σ hSmooth A H hH)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ W
  · change (LF H).val q * φ.val q = 0
    rw [hHW q hq, zero_mul]
  · change (LF H).val q * φ.val q = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hφ h)), mul_zero]

/-- **The local form of a log-norm**: near every `y`, `u = D(y) log |Φ_y − Φ_y(y)| + H` with `H`
real, smooth and `Δ_F`-harmonic near `y`, and no other point of `supp D` nearby. -/
def ArakelovLogLocalForm (u : Pt → ℝ) (D : Pt →₀ ℤ) : Prop :=
  ∀ y : Pt, ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧
    W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
    (∀ x ∈ D.support, x ∈ W → x = y) ∧
    ∃ H : Sm, (∀ q, (H.val q).im = 0) ∧ (∀ q ∈ W, (LF H).val q = 0) ∧
      ∀ q ∈ W, q ≠ y → u q = (D y : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
        arakelovGreenPoleChart C σ hSmooth y y‖ + (H.val q).re

/-- `Σ_x D_x φ(x) = D(y) φ(y)` when `supp φ` meets `supp D` at most in `y`. -/
theorem arakelovDivisor_sum_eq_single (D : Pt →₀ ℤ) (y : Pt) (W : Set Pt)
    (hW : ∀ x ∈ D.support, x ∈ W → x = y) (φ : Pt → ℂ) (hφ : tsupport φ ⊆ W) :
    (D.sum fun x n => (n : ℂ) * φ x) = (D y : ℂ) * φ y := by
  by_cases hy : y ∈ D.support
  · rw [Finsupp.sum, Finset.sum_eq_single y]
    · intro x hx hxy
      have : x ∉ W := fun h => hxy (hW x hx h)
      rw [image_eq_zero_of_notMem_tsupport (fun h => this (hφ h)), mul_zero]
    · intro h; exact absurd hy h
  · rw [Finsupp.notMem_support_iff.mp hy, Int.cast_zero, zero_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have : x ∉ W := fun h => hxy (hW x hx h)
    rw [image_eq_zero_of_notMem_tsupport (fun h => this (hφ h)), mul_zero]

/-- Points are null for `μ_A`. -/
theorem arakelovCur_ae_ne (y : Pt) : ∀ᵐ q ∂μ, q ≠ y := by
  rw [ae_iff]
  simpa using arakelovGlobalAreaMeasure_singleton C σ hSmooth P A y

/-- **Local currents.** On a local-form neighbourhood `W` of `y`: `u · t ∈ L¹` for smooth `t`
supported in `W`, and `∫ u Δ_F φ = −Σ_x D_x φ(x)` for smooth `φ` supported in `W`. -/
theorem arakelovLog_localCurrent (u : Pt → ℝ) (D : Pt →₀ ℤ) (y : Pt) (W : Set Pt)
    (hWs : W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source)
    (hWD : ∀ x ∈ D.support, x ∈ W → x = y) (H : Sm) (hH : ∀ q, (H.val q).im = 0)
    (hHW : ∀ q ∈ W, (LF H).val q = 0)
    (hu : ∀ q ∈ W, q ≠ y → u q = (D y : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
        arakelovGreenPoleChart C σ hSmooth y y‖ + (H.val q).re) :
    (∀ t : Sm, tsupport t.val ⊆ W → Integrable (fun q => ((u q : ℝ) : ℂ) * t.val q) μ) ∧
    ∀ φ : Sm, tsupport φ.val ⊆ W →
      Integrable (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) μ ∧
      (∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * φ.val x) := by
  set ℓ : Pt → ℂ := fun q => ((Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
    arakelovGreenPoleChart C σ hSmooth y y‖ : ℝ) : ℂ) with hℓ
  have hHc : Continuous H.val := complexFibreSmoothScalar_continuous C σ hSmooth H
  have hHre : ∀ q, (((H.val q).re : ℝ) : ℂ) = H.val q := fun q =>
    Complex.ext (by simp) (by simp [hH q])
  -- the a.e. decomposition against any `g` vanishing off `W`
  have hdecomp : ∀ g : Pt → ℂ, (∀ q, q ∉ W → g q = 0) →
      (fun q => ((u q : ℝ) : ℂ) * g q) =ᵐ[μ]
        fun q => (D y : ℂ) * (ℓ q * g q) + H.val q * g q := by
    intro g hg
    filter_upwards [arakelovCur_ae_ne C σ hSmooth P A y] with q hq
    by_cases hqW : q ∈ W
    · rw [hu q hqW hq]
      push_cast
      rw [hHre]
      simp only [hℓ]
      ring
    · rw [hg q hqW]; ring
  refine ⟨fun t ht => ?_, fun φ hφ => ?_⟩
  · have h1 := arakelovChartLog_mul_smooth_integrable C σ hSmooth P A y t (ht.trans hWs)
    have h2 : Integrable (fun q => H.val q * t.val q) μ :=
      complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (hHc.mul (complexFibreSmoothScalar_continuous C σ hSmooth t))
    exact ((h1.const_mul (D y : ℂ)).add h2).congr (hdecomp t.val
      (fun q hq => image_eq_zero_of_notMem_tsupport (fun h => hq (ht h)))).symm
  · have hz : ∀ q, q ∉ W → (LF φ).val q = 0 := fun q hq =>
      arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport (A := A) φ q (fun h => hq (hφ h))
    obtain ⟨h1i, h1e⟩ := arakelovChartLogPoincareLelong_holds C σ hSmooth P A y φ (hφ.trans hWs)
    have h2i : Integrable (fun q => H.val q * (LF φ).val q) μ :=
      complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (hHc.mul (complexFibreSmoothScalar_continuous C σ hSmooth _))
    have h2e := arakelovHarmonic_test_integral_zero C σ hSmooth P A H φ hH W hHW hφ
    refine ⟨((h1i.const_mul (D y : ℂ)).add h2i).congr (hdecomp _ hz).symm, ?_⟩
    rw [integral_congr_ae (hdecomp _ hz), integral_add (h1i.const_mul _) h2i, integral_const_mul,
      h1e, h2e, add_zero, arakelovDivisor_sum_eq_single C σ D y W hWD φ.val hφ]
    ring

/-- A real smooth function times a smooth scalar. -/
def arakelovSmoothRealMul (r : Pt → ℝ)
    (hr : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiff (modelWithCornersSelf ℝ ℂ) 𝓘(ℝ, ℝ) ∞ r) (φ : Sm) : Sm := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun x => (r x : ℂ) * φ.val x, ?_⟩
  have hr' : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (fun x => (r x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp_contMDiff hr
  exact (contDiff_mul (𝕜 := ℝ)).comp_contMDiff (hr'.prodMk_space φ.property)

/-- **Poincaré–Lelong from the local form** (partition of unity). -/
theorem arakelovLog_current_of_localForm (u : Pt → ℝ) (D : Pt →₀ ℤ)
    (h : ArakelovLogLocalForm C σ hSmooth A u D) :
    Integrable u μ ∧ ∀ φ : Sm,
      Integrable (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) μ ∧
      (∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * φ.val x) := by
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  choose W hWo hyW hWs hWD H hH hHW hu using h
  have hloc := fun y => arakelovLog_localCurrent C σ hSmooth P A u D y (W y) (hWs y) (hWD y)
    (H y) (hH y) (hHW y) (hu y)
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
  let φi : Sm → t → Sm := fun φ i => arakelovSmoothRealMul C σ hSmooth (ρ i) (ρ i).contMDiff φ
  have hφi_val : ∀ φ i x, (φi φ i).val x = (ρ i x : ℂ) * φ.val x := fun _ _ _ => rfl
  have hφi_supp : ∀ φ i, tsupport (φi φ i).val ⊆ W i.1 := by
    intro φ i
    have hsub : tsupport (fun x => ((ρ i x : ℝ) : ℂ)) ⊆ tsupport (ρ i) :=
      closure_mono (fun x hx h => hx (by simp [h]))
    change tsupport (fun x => ((ρ i x : ℝ) : ℂ) * φ.val x) ⊆ W i.1
    exact (tsupport_mul_subset_left.trans hsub).trans (hρ i)
  have hφ_sum : ∀ φ : Sm, φ = ∑ i : t, φi φ i := by
    intro φ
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
  have hLF_sum : ∀ φ : Sm, ∀ q, (LF φ).val q = ∑ i : t, (LF (φi φ i)).val q := by
    intro φ q
    conv_lhs => rw [hφ_sum φ]
    change (LFh (∑ i : t, φi φ i)).val q = _
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    rfl
  refine ⟨?_, fun φ => ?_⟩
  · -- integrability of `u`, through the partition `1 = Σ ρ_i`
    let one : Sm := complexFibreSmoothScalarConstant C σ hSmooth 1
    have hi : ∀ i : t, Integrable (fun q => ((u q : ℝ) : ℂ) * (φi one i).val q) μ :=
      fun i => (hloc i.1).1 _ (hφi_supp one i)
    have hI := (integrable_finset_sum (Finset.univ : Finset t)
      (f := fun i q => ((u q : ℝ) : ℂ) * (φi one i).val q) fun i _ => hi i).re
    refine hI.congr (Eventually.of_forall fun q => ?_)
    have h1 : ∑ i : t, (φi one i).val q = 1 := by
      simp only [hφi_val]
      change ∑ i : t, ((ρ i q : ℝ) : ℂ) * 1 = 1
      simp only [mul_one]
      rw [← Complex.ofReal_sum, hsum q, Complex.ofReal_one]
    change RCLike.re (∑ i : t, ((u q : ℝ) : ℂ) * (φi one i).val q) = u q
    rw [← Finset.mul_sum, h1, mul_one, RCLike.re_to_complex, Complex.ofReal_re]
  · have hi : ∀ i : t, Integrable (fun q => ((u q : ℝ) : ℂ) * (LF (φi φ i)).val q) μ ∧
        (∫ q, ((u q : ℝ) : ℂ) * (LF (φi φ i)).val q ∂μ) =
          -(D.sum fun x n => (n : ℂ) * (φi φ i).val x) :=
      fun i => (hloc i.1).2 _ (hφi_supp φ i)
    have hfun : (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) =
        fun q => ∑ i : t, ((u q : ℝ) : ℂ) * (LF (φi φ i)).val q := by
      funext q
      rw [hLF_sum φ q, Finset.mul_sum]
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

end OnePlace

/-! ### All places: `ArakelovPrincipalLogAbsCurrent` -/

section MultiPlace
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovCurTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovCurMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- **Named analytic Prop (local form of `log |f|_w`).** At every place, near every point `y`,
`log |f|_w = (div f)_{w,y} · log |Φ_y − Φ_y(y)| + H` with `H` real, smooth and harmonic near
`y`. -/
def ArakelovPrincipalLogAbsLocalForm (f : C.X.functionFieldˣ) : Prop :=
  ∀ w : InfinitePlace K,
    ArakelovLogLocalForm C w.embedding hSmooth (A w)
      (arakelovLogAbs C w.embedding (f : C.X.functionField))
      (arakelovPrincipalComplexDivisor C hregular hdim f w)

/-- **`ArakelovPrincipalLogAbsCurrent` from the local form.** -/
theorem arakelovPrincipalLogAbsCurrent_of_localForm (f : C.X.functionFieldˣ)
    (h : ArakelovPrincipalLogAbsLocalForm C hregular hdim hSmooth A f) :
    ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f := by
  intro w
  exact arakelovLog_current_of_localForm C w.embedding hSmooth (P w) (A w) _ _ (h w)

end MultiPlace

end ArithCoh.Faltings.RR
