import FaltingsArakelovPrincipalPoints

/-! # A02 (M5b-close), weak route: Green's expansion of `log |f|` from its current

Single fibre (`μ = μ_A`, `V = μ(X_σ)`):

* `arakelovWeakHarmonic_eq_mean`: an integrable real `u`, continuous off a finite set `Z`, with
  `∫ u · Δ_F φ dμ = 0` for every smooth `φ`, equals `V⁻¹ ∫ u dμ` off `Z` (weak "harmonic ⇒
  constant": solve `Δ_F t = h − mean h` with the HEAD smooth solver, so `∫ (u − c) h = 0` for all
  smooth real `h`; test with `h = χ²` for a smooth cutoff `χ`).

All places (`D_w = arakelovPrincipalComplexDivisor f w`, `Z_w = arakelovPrincipalPointSet f w`):

* `arakelovPrincipalComplexDivisor_degree`: `deg D_w = deg_K (div f) = 0`.
* `arakelovGreenLogNorm_continuousOn`: `Σ n_x log G(x,·)` is continuous off its support.
* `arakelovPrincipal_greenExpansion_pointwise_of_current`: off `Z_w`,
  `log |f|_w = Σ_q ord_q(f) Σ_{x∈q_w} log G_w(x,·) − c_w(f)`, from the two named analytic Props
  - `ArakelovPrincipalLogAbsCurrent` (Poincaré–Lelong for `f`: `log |f|_w ∈ L¹` and
    `∫ log |f|_w Δ_F φ = −Σ_x (D_w)_x φ(x)`), and
  - `ArakelovPrincipalLogAbsContinuous` (`log |f|_w` is continuous off `Z_w`).
  These replace `ArakelovPrincipalLocalStructure`; no smooth `s` is needed.
* `arakelovPrincipal_greenExpansion_of_current`: the summed `ArakelovPrincipalGreenExpansion`.
* `arakelovPrincipal_pair_eq_zero_of_current`: M5b in this form.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K]

section OnePlace
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLocalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovLocalMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovLocalBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- The square of a smooth scalar. -/
def arakelovSmoothScalarSq (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun x => χ.val x * χ.val x, ?_⟩
  exact (contDiff_mul (𝕜 := ℝ)).comp_contMDiff (χ.property.prodMk_space χ.property)

include hConnected in
/-- Orthogonality to Laplacians gives orthogonality to every mean-zero real smooth scalar. -/
theorem arakelovWeak_orth_meanZero (u : Pt → ℝ)
    (hweak : ∀ φ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ = 0)
    (g : complexFibreSmoothScalarSubmodule C σ hSmooth) (hg : ∀ p, (g.val p).im = 0)
    (hg0 : (∫ q, g.val q ∂μ) = 0) :
    ∫ q, u q * (g.val q).re ∂μ = 0 := by
  obtain ⟨v, -, hv, -, -⟩ :=
    complexFibreScalar_exists_real_smooth_meanZero_solution C σ hSmooth P A hConnected g hg hg0
  have hLv : ∀ q, (LF v).val q = (2 / (Real.pi : ℂ)) * g.val q := by
    intro q
    change ((2 / (Real.pi : ℂ)) • complexFibreSmoothScalarLaplacian C σ hSmooth A v).val q = _
    rw [hv]
    rfl
  have h := hweak v
  simp only [hLv] at h
  have h2 : (fun q => ((u q : ℝ) : ℂ) * ((2 / (Real.pi : ℂ)) * g.val q)) =
      fun q => (2 / (Real.pi : ℂ)) * (((u q * (g.val q).re : ℝ)) : ℂ) := by
    funext q
    have hgq : g.val q = (((g.val q).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hg q])
    rw [hgq]
    push_cast
    simp only [Complex.ofReal_re]
    ring
  rw [h2, integral_const_mul, integral_complex_ofReal] at h
  have hpi : (2 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi

include hConnected in
/-- **Weak harmonic ⇒ constant.** -/
theorem arakelovWeakHarmonic_eq_mean (u : Pt → ℝ) (Z : Finset Pt) (hu : Integrable u μ)
    (hcont : ContinuousOn u ((Z : Set Pt)ᶜ))
    (hweak : ∀ φ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ = 0)
    (y : Pt) (hy : y ∉ Z) :
    u y = (Measure.real μ univ)⁻¹ * ∫ q, u q ∂μ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  letI : T2Space Pt := complexRationalPoint_t2Space C σ
  letI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  set V := Measure.real μ univ with hVdef
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A y
  set c := V⁻¹ * ∫ q, u q ∂μ with hc
  -- bounded smooth multipliers
  have hbdd : ∀ h : complexFibreSmoothScalarSubmodule C σ hSmooth,
      Integrable (fun q => u q * (h.val q).re) μ := by
    intro h
    have hcr : Continuous fun q => (h.val q).re :=
      Complex.continuous_re.comp (complexFibreSmoothScalar_continuous C σ hSmooth h)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcr.continuousOn
    have := hu.bdd_mul (c := B) hcr.aestronglyMeasurable
      (Eventually.of_forall fun q => hB q (mem_univ q))
    simpa only [mul_comm] using this
  -- orthogonality of `u - c` to every real smooth scalar
  have horth : ∀ h : complexFibreSmoothScalarSubmodule C σ hSmooth, (∀ p, (h.val p).im = 0) →
      ∫ q, (u q - c) * (h.val q).re ∂μ = 0 := by
    intro h hh
    have hhi : Integrable h.val μ :=
      complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (complexFibreSmoothScalar_continuous C σ hSmooth h)
    set m : ℂ := (((V)⁻¹ : ℝ) : ℂ) * ∫ q, h.val q ∂μ with hm
    have hmre : m.im = 0 := by
      have hI := integral_im hhi
      simp only [RCLike.im_to_complex, hh, integral_zero] at hI
      rw [hm, Complex.mul_im, Complex.ofReal_im, zero_mul, Complex.ofReal_re, ← hI, mul_zero,
        add_zero]
    let g := h - complexFibreSmoothScalarConstant C σ hSmooth m
    have hgval : ∀ q, g.val q = h.val q - m := fun q => rfl
    have hgr : ∀ q, (g.val q).im = 0 := fun q => by rw [hgval, Complex.sub_im, hh, hmre, sub_zero]
    have hg0 : (∫ q, g.val q ∂μ) = 0 := by
      simp only [hgval]
      rw [integral_sub hhi (integrable_const m), integral_const, Complex.real_smul, hm,
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV, Complex.ofReal_one, one_mul,
        sub_self]
    have h0 := arakelovWeak_orth_meanZero C σ hSmooth P A hConnected u hweak g hgr hg0
    simp only [hgval, Complex.sub_re] at h0
    have hre : ∫ q, (h.val q).re ∂μ = (∫ q, h.val q ∂μ).re := by
      have := integral_re hhi
      simpa only [RCLike.re_to_complex] using this
    have hmr : m.re = V⁻¹ * ∫ q, (h.val q).re ∂μ := by
      rw [hm, Complex.re_ofReal_mul, hre]
    have hsplit : (fun q => u q * ((h.val q).re - m.re)) =
        fun q => u q * (h.val q).re - m.re * u q := by funext q; ring
    rw [hsplit, integral_sub (hbdd h) (hu.const_mul _), integral_const_mul] at h0
    have hsplit2 : (fun q => (u q - c) * (h.val q).re) =
        fun q => u q * (h.val q).re - c * (h.val q).re := by funext q; ring
    have hhr : Integrable (fun q => (h.val q).re) μ := hhi.re
    rw [hsplit2, integral_sub (hbdd h) (hhr.const_mul _), integral_const_mul]
    rw [hmr] at h0
    rw [hc]
    linear_combination h0
  -- localisation at `y`
  by_contra hne
  set d := u y - c with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hZc : IsOpen ((Z : Set Pt)ᶜ) := (Z.finite_toSet.isClosed).isOpen_compl
  have hFc : ContinuousOn (fun q => (u q - c) * d) ((Z : Set Pt)ᶜ) :=
    (hcont.sub continuousOn_const).mul continuousOn_const
  let W : Set Pt := (Z : Set Pt)ᶜ ∩ (fun q => (u q - c) * d) ⁻¹' Ioi 0
  have hW : IsOpen W := hFc.isOpen_inter_preimage hZc isOpen_Ioi
  have hyW : y ∈ W := ⟨by simpa using hy, by
    change 0 < (u y - c) * d
    rw [← hd]; exact mul_self_pos.mpr hd0⟩
  obtain ⟨χ, hχr, hχ1, hχs⟩ := complexFibre_exists_real_smooth_point_cutoff C σ hSmooth y W hW hyW
  let h := arakelovSmoothScalarSq C σ hSmooth χ
  have hhval : ∀ q, h.val q = χ.val q * χ.val q := fun q => rfl
  have hhr : ∀ q, (h.val q).im = 0 := fun q => by
    rw [hhval, Complex.mul_im, hχr q, zero_mul, mul_zero, add_zero]
  have hhre : ∀ q, (h.val q).re = (χ.val q).re ^ 2 := fun q => by
    rw [hhval, Complex.mul_re, hχr q, mul_zero, sub_zero, sq]
  have h0 := horth h hhr
  -- the integrand `(u - c) d h` is nonnegative and vanishes a.e.
  let F : Pt → ℝ := fun q => (u q - c) * d * (h.val q).re
  have hFnn : ∀ q, 0 ≤ F q := by
    intro q
    change 0 ≤ (u q - c) * d * (h.val q).re
    rw [hhre]
    by_cases hq : q ∈ W
    · exact mul_nonneg (le_of_lt hq.2) (sq_nonneg _)
    · have : χ.val q = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hq (hχs h'))
      rw [this, Complex.zero_re]; simp
  have hFint : Integrable F μ := by
    have := (hbdd h).sub ((hu.re.const_mul 0).add ((integrable_const c).mul_const 0))
    have h2 : Integrable (fun q => (u q - c) * (h.val q).re) μ := by
      have hhi : Integrable (fun q => (h.val q).re) μ :=
        (complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
          (complexFibreSmoothScalar_continuous C σ hSmooth h)).re
      have : (fun q => (u q - c) * (h.val q).re) =
          fun q => u q * (h.val q).re - c * (h.val q).re := by funext q; ring
      rw [this]; exact (hbdd h).sub (hhi.const_mul c)
    have : F = fun q => d * ((u q - c) * (h.val q).re) := by funext q; change _ = _; ring
    rw [this]; exact h2.const_mul d
  have hF0 : ∫ q, F q ∂μ = 0 := by
    have : F = fun q => d * ((u q - c) * (h.val q).re) := by funext q; change _ = _; ring
    rw [this, integral_const_mul, h0, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun q => hFnn q) hFint).mp hF0
  -- but `F > 0` on a neighbourhood of `y`
  obtain ⟨N, hNy, hN⟩ := Filter.eventually_iff_exists_mem.mp hχ1
  obtain ⟨U, hUN, hUo, hyU⟩ := mem_nhds_iff.mp hNy
  have hpos : 0 < μ (U ∩ W) :=
    arakelovAreaMeasure_pos_of_isOpen C σ hSmooth P A (hUo.inter hW) ⟨hyU, hyW⟩
  have hnull : μ (U ∩ W) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    apply measure_mono_null _ hae
    intro q hq
    have hq1 : χ.val q = 1 := hN q (hUN hq.1)
    change F q ≠ 0
    change (u q - c) * d * (h.val q).re ≠ 0
    rw [hhre, hq1, Complex.one_re, one_pow, mul_one]
    exact (ne_of_gt hq.2.2)
  exact hpos.ne' hnull

end OnePlace

/-! ### All places -/

section MultiPlace
variable (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLocalTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovLocalMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

omit [IsIntegral C.X] in
theorem arakelovList_single_apply_eq_zero {α : Type*} (l : List α) (x : α)
    (hx : ∀ y ∈ l, y ≠ x) : (l.map fun y => Finsupp.single y (1 : ℤ)).sum x = 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
      rw [Finsupp.single_apply, if_neg (hx y List.mem_cons_self), ih fun z hz => hx z
        (List.mem_cons_of_mem _ hz), add_zero]

/-- The support of `div f` on `X_w` lies in the points of `div f`. -/
theorem arakelovPrincipalComplexDivisor_support (f : C.X.functionFieldˣ) (w : InfinitePlace K) :
    (arakelovPrincipalComplexDivisor C hregular hdim f w).support ⊆
      arakelovPrincipalPointSet C hregular hdim f w := by
  intro x hx
  by_contra hxZ
  apply Finsupp.mem_support_iff.mp hx
  unfold arakelovPrincipalComplexDivisor
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finsupp.smul_apply, arakelovList_single_apply_eq_zero, smul_zero]
  rintro y hy rfl
  exact hxZ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr hy⟩)

/-- **`deg (div f)_w = 0`.** -/
theorem arakelovPrincipalComplexDivisor_degree (f : C.X.functionFieldˣ) (w : InfinitePlace K) :
    arakelovDivisorDegree (arakelovPrincipalComplexDivisor C hregular hdim f w) = 0 := by
  let φ : (ComplexRationalPoint C w.embedding →₀ ℤ) →+ ℝ := AddMonoidHom.mk'
    (fun D => arakelovDivisorDegree D) (fun a b => by
      change Finsupp.sum (a + b) (fun _ n => (n : ℝ)) =
        Finsupp.sum a (fun _ n => (n : ℝ)) + Finsupp.sum b (fun _ n => (n : ℝ))
      rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring)
  have hsingle : ∀ x, φ (Finsupp.single x 1) = 1 := fun x => by
    change arakelovDivisorDegree (Finsupp.single x (1 : ℤ)) = 1
    unfold arakelovDivisorDegree
    rw [Finsupp.sum_single_index] <;> simp
  change φ _ = 0
  unfold arakelovPrincipalComplexDivisor
  rw [map_sum]
  have hq : ∀ q ∈ (actualRRFiniteOrdDivisor C hregular f).support,
      φ (actualRRFiniteOrdDivisor C hregular f q •
        ((arakelovPrimePoints C hregular hdim q w).map fun x => Finsupp.single x (1 : ℤ)).sum) =
      ((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ) *
        RR.primeGenericDegree C hregular hdim q := by
    intro q _
    rw [map_zsmul, zsmul_eq_mul, map_list_sum, List.map_map]
    congr 1
    have hl : ((arakelovPrimePoints C hregular hdim q w).map (φ ∘ fun x =>
        Finsupp.single x (1 : ℤ))).sum = ((arakelovPrimePoints C hregular hdim q w).length : ℝ) := by
      simp only [Function.comp_def, hsingle, List.map_const', List.sum_replicate, nsmul_eq_mul,
        mul_one]
    rw [hl]
    by_cases hqh : (C.f q.1).asIdeal = ⊥
    · exact arakelovPrimePoints_length C hregular hdim q hqh w
    · rw [RR.primeGenericDegree_vertical C hregular hdim q hqh]
      simp [arakelovPrimePoints, dif_neg hqh]
  rw [Finset.sum_congr rfl hq]
  have h := arakelovPrincipal_genericDegree C hregular hdim f
  unfold finiteGenericDegree Finsupp.sum at h
  exact h

omit [IsIntegral C.X] in
/-- `Σ_x n_x log G(x, ·)` is continuous off the support of `n`. -/
theorem arakelovGreenLogNorm_continuousOn (w : InfinitePlace K)
    (D : ComplexRationalPoint C w.embedding →₀ ℤ) :
    ContinuousOn (arakelovGreenLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) D)
      ((D.support : Set (ComplexRationalPoint C w.embedding))ᶜ) := by
  have hfun : arakelovGreenLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) D =
      fun q => ∑ x ∈ D.support, (D x : ℝ) * Real.log (complexFibreMultiplicativeGreen C
        w.embedding hSmooth (P w) (A w) (hConnected w) x q) := by
    funext q; rfl
  rw [hfun]
  refine continuousOn_finset_sum _ fun x hx q hq => ?_
  have hxq : q ≠ x := fun h => hq (h ▸ hx)
  refine ContinuousAt.continuousWithinAt ?_
  exact continuousAt_const.mul ((complexFibreMultiplicativeGreen_continuous C w.embedding hSmooth
    (P w) (A w) (hConnected w) x).continuousAt.log (complexFibreMultiplicativeGreen_pos C
      w.embedding hSmooth (P w) (A w) (hConnected w) x q hxq).ne')

/-- **Poincaré–Lelong for `f` (named analytic Prop).** At every `w`, `log |f|_w` is integrable and
`∫ log |f|_w · Δ_F φ dμ_A = −Σ_x (div f)_{w,x} φ(x)` for every smooth `φ`. -/
def ArakelovPrincipalLogAbsCurrent (f : C.X.functionFieldˣ) : Prop :=
  ∀ w : InfinitePlace K,
    Integrable (arakelovLogAbs C w.embedding (f : C.X.functionField))
      (complexFibreGlobalAreaMeasure C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
        (P w) (A w)) ∧
    ∀ φ : complexFibreSmoothScalarSubmodule C w.embedding hSmooth,
      Integrable (fun q => ((arakelovLogAbs C w.embedding (f : C.X.functionField) q : ℝ) : ℂ) *
          (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q)
        (complexFibreGlobalAreaMeasure C w.embedding hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) ∧
      (∫ q, ((arakelovLogAbs C w.embedding (f : C.X.functionField) q : ℝ) : ℂ) *
          (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q
          ∂complexFibreGlobalAreaMeasure C w.embedding hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) =
        -((arakelovPrincipalComplexDivisor C hregular hdim f w).sum fun p n =>
          (n : ℂ) * φ.val p)

/-- **Continuity of `log |f|_w` off the points of `div f` (named analytic Prop).** -/
def ArakelovPrincipalLogAbsContinuous (f : C.X.functionFieldˣ) : Prop :=
  ∀ w : InfinitePlace K,
    ContinuousOn (arakelovLogAbs C w.embedding (f : C.X.functionField))
      ((arakelovPrincipalPointSet C hregular hdim f w : Set (ComplexRationalPoint C w.embedding))ᶜ)

/-- **Green's expansion, pointwise, from the current of `log |f|`.** -/
theorem arakelovPrincipal_greenExpansion_pointwise_of_current (f : C.X.functionFieldˣ)
    (hC : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f)
    (hK : ArakelovPrincipalLogAbsContinuous C hregular hdim f)
    (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding)
    (hy : y ∉ arakelovPrincipalPointSet C hregular hdim f w) :
    arakelovLogAbs C w.embedding (f : C.X.functionField) y =
      arakelovGreenLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w)
          (arakelovPrincipalComplexDivisor C hregular hdim f w) y -
        arakelovPrincipalFibreCoeff C hSmooth P A f w := by
  set D := arakelovPrincipalComplexDivisor C hregular hdim f w
  set F := arakelovLogAbs C w.embedding (f : C.X.functionField)
  set G := arakelovGreenLogNorm C w.embedding hSmooth (P w) (A w) (hConnected w) D
  obtain ⟨hFi, hFc⟩ := hC w
  have hGi := (arakelovGreenLogNorm_integrable_and_integral C w.embedding hSmooth (P w) (A w)
    (hConnected w) D)
  have hcont : ContinuousOn (fun q => F q - G q)
      ((arakelovPrincipalPointSet C hregular hdim f w : Set (ComplexRationalPoint C w.embedding))ᶜ) :=
    (hK w).sub ((arakelovGreenLogNorm_continuousOn C hSmooth P A hConnected w D).mono
      (Set.compl_subset_compl.mpr (by
        exact_mod_cast arakelovPrincipalComplexDivisor_support C hregular hdim f w)))
  have hweak : ∀ φ : complexFibreSmoothScalarSubmodule C w.embedding hSmooth,
      ∫ q, (((F q - G q : ℝ)) : ℂ) *
          (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q
        ∂complexFibreGlobalAreaMeasure C w.embedding hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w) = 0 := by
    intro φ
    obtain ⟨hi1, he1⟩ := hFc φ
    obtain ⟨hi2, he2⟩ := arakelovGreenLogNorm_current C w.embedding hSmooth (P w) (A w)
      (hConnected w) D φ
    have hfun : (fun q => (((F q - G q : ℝ)) : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q) =
        fun q => ((F q : ℝ) : ℂ) *
            (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q -
          ((G q : ℝ) : ℂ) *
            (complexFibreSmoothScalarFaltingsLaplacian C w.embedding hSmooth (A w) φ).val q := by
      funext q; push_cast; ring
    rw [hfun, integral_sub hi1 hi2, he1, he2, arakelovPrincipalComplexDivisor_degree, zero_div,
      Complex.ofReal_zero, zero_mul, add_zero, sub_self]
  have h := arakelovWeakHarmonic_eq_mean C w.embedding hSmooth (P w) (A w) (hConnected w)
    (fun q => F q - G q) (arakelovPrincipalPointSet C hregular hdim f w) (hFi.sub hGi.1) hcont
    hweak y hy
  rw [integral_sub hFi hGi.1, hGi.2, sub_zero] at h
  unfold arakelovPrincipalFibreCoeff
  linarith

/-- **`ArakelovPrincipalGreenExpansion` from the current of `log |f|`.** -/
theorem arakelovPrincipal_greenExpansion_of_current (f : C.X.functionFieldˣ)
    (hC : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f)
    (hK : ArakelovPrincipalLogAbsContinuous C hregular hdim f) :
    ArakelovPrincipalGreenExpansion C hregular hdim hSmooth P A hConnected f := by
  intro p hp hpf w
  have hLp : arakelovPrimePoints C hregular hdim p w =
      (letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
        RR.horizontalCartier_isIntegral C hregular hdim p hp
      primeHorizontalOrderedPoints C (RR.horizontalCartier C hregular hdim p hp) w.embedding) :=
    dif_pos hp
  have hsum : arakelovPrincipalPointLogSum C hregular hdim f p hp w =
      ((arakelovPrimePoints C hregular hdim p w).map fun y =>
        arakelovLogAbs C w.embedding (f : C.X.functionField) y).sum := by
    rw [hLp]; rfl
  have hpt : ∀ y ∈ arakelovPrimePoints C hregular hdim p w,
      arakelovLogAbs C w.embedding (f : C.X.functionField) y =
        (∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support,
          (-((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ)) *
            ((arakelovPrimePoints C hregular hdim q w).map fun x =>
              (complexFibreNormalizedLogPotential C w.embedding hSmooth (P w) (A w)
                (hConnected w) x y).re).sum) -
          arakelovPrincipalFibreCoeff C hSmooth P A f w := by
    intro y hy
    have hyZ := arakelovPrincipal_points_disjoint C hregular hdim f p hp hpf w y hy
    rw [arakelovPrincipal_greenExpansion_pointwise_of_current C hregular hdim hSmooth P A
      hConnected f hC hK w y hyZ, arakelovGreenLogNorm_principalComplexDivisor]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [neg_mul, ← mul_neg]
    congr 1
    rw [arakelovList_neg_sum]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have hxy : y ≠ x := by
      rintro rfl
      exact hyZ (Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr hx⟩)
    rw [complexFibreMultiplicativeGreen_apply_of_ne C w.embedding hSmooth (P w) (A w)
      (hConnected w) x y hxy, Real.log_exp]
  rw [hsum, List.map_congr_left hpt, arakelovList_sum_sub,
    arakelovPrimePoints_length C hregular hdim p hp w]
  simp only [arakelovPrimeGreenIntersection_eq_points C hregular hdim hSmooth P A hConnected p _ hp w]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- **M5b** from Poincaré–Lelong for `f`, continuity of `log |f|` off its points, the finite
product formula and the in-support balance. -/
theorem arakelovPrincipal_pair_eq_zero_of_current
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hC : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f)
    (hK : ArakelovPrincipalLogAbsContinuous C hregular hdim f)
    (hF : ArakelovPrincipalFiniteProduct C hregular hdim f)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_parts S f
    (arakelovPrincipal_greenExpansion_of_current C hregular hdim hSmooth P A hConnected f hC hK)
    hF hS D

end MultiPlace

end ArithCoh.Faltings.RR
