import FaltingsArakelovVolumeClaimProof

/-! # Theorem 2, analytic core: `Σ_{k≠l} log G(P_k, P_l) ≤ ε r² + C r` on `X_σ` (M17)

Faltings, *Calculus on arithmetic surfaces*, p. 399 [p✓]: "It is thus sufficient to show that
`sup(Π_{j≠k} G(P_j, P_k))` can be bounded by `exp(εr²)`, or that `sup Σ_{j≠k} g(P_j, P_k)` is
bounded by `εr²`, for `r` big enough." The proof combines
* the **Claim** of p. 400, `g ≤ (1−ε) g̃_n + ε + ε sup g` (T2-b, `arakelovSmoothingClaim`, MJR),
* the **spectral step** of p. 399, `Σ_{k≠l} g̃_n(P_k, P_l) ≤ (1/inf λ_m) Σ_k ∫ K_n(P_k, R)² dμ_R`
  (`arakelovGreenSmoothing_offDiagonal_le`), and
* `sup K_n ≤ C n²`, `∫ K_n(P, ·) = 1`, so that `∫ K_n(P_k, ·)² ≤ C n²`.

Proved here (for every smooth area density `A`, in particular `μ_Ar`, on a preconnected `X_σ`):
* `faltingsT2_logGreen_bddAbove`: `sup_{P≠Q} log G(P, Q) < ∞` (compactness of `X_σ × X_σ`, joint
  regularity `arakelovGreenJointRegularity`: continuity off the diagonal, `log|z(x) − z(y)| + h`
  near it);
* `faltingsT2_smoothed_eq_inner`: `g̃_n(P, Q) = re⟪K_n(P, ·), 𝒢 K_n(Q, ·)⟫`;
* **`faltingsT2_greenSum_le`**: for every `ε > 0` there is `C` with
  `Σ_k Σ_{l≠k} log G(P_k, P_l) ≤ ε r² + C r` for all `r` and all distinct `P₁, …, P_r`;
* `faltingsT2_greenProduct_le`: the same for `Π_{j≠k} G(P_j, P_k) ≤ exp(ε r² + C r)`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology InnerProductSpace
namespace ArithCoh.Faltings.Theorem2

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsT2GreenSumPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance faltingsT2GreenSumPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance faltingsT2GreenSumPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance faltingsT2GreenSumPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
local instance faltingsT2GreenSumPointCompact :
    CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "Kr" => arakelovSmoothingKernel C σ hSmooth P A
local notation "𝒢" => arakelovScalarGreenOperator C σ hSmooth P A

/-- **`log G` is bounded above off the diagonal.** -/
theorem faltingsT2_logGreen_bddAbove :
    ∃ M : ℝ, ∀ p q : Pt, p ≠ q →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤ M := by
  obtain ⟨hoff, hdiag⟩ := arakelovGreenJointRegularity C σ hSmooth P A hConnected
  set f : Pt × Pt → ℝ := fun x =>
    Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x.1 x.2) with hf
  have key : ∃ M : ℝ, ∀ x ∈ (univ : Set (Pt × Pt)), x.1 ≠ x.2 → f x ≤ M := by
    refine isCompact_univ.induction_on
      (p := fun S : Set (Pt × Pt) => ∃ M : ℝ, ∀ x ∈ S, x.1 ≠ x.2 → f x ≤ M)
      ⟨0, fun x hx => absurd hx (Set.notMem_empty x)⟩
      (fun s t hst ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hst hx)⟩)
      (fun s t ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun x hx hne => by
        rcases hx with hx | hx
        · exact (hM x hx hne).trans (le_max_left _ _)
        · exact (hM' x hx hne).trans (le_max_right _ _)⟩) ?_
    rintro ⟨a, b⟩ -
    rw [nhdsWithin_univ]
    by_cases hab : a = b
    · subst hab
      obtain ⟨U, hU, hUs, h, hh, hsplit⟩ := hdiag a
      have haU : a ∈ U := mem_of_mem_nhds hU
      set z := arakelovGreenPoleChart C σ hSmooth a
      have hzc : ContinuousAt z a := z.continuousAt (hUs haU)
      have hz : z ⁻¹' ball (z a) (1 / 2) ∈ 𝓝 a := hzc.preimage_mem_nhds (ball_mem_nhds _ (by norm_num))
      have hUU : U ×ˢ U ∈ 𝓝 (a, a) := prod_mem_nhds hU hU
      have hhc : ContinuousAt h (a, a) := hh.continuousAt hUU
      have hh1 : h ⁻¹' Iio (h (a, a) + 1) ∈ 𝓝 (a, a) :=
        hhc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
      refine ⟨(U ∩ z ⁻¹' ball (z a) (1 / 2)) ×ˢ (U ∩ z ⁻¹' ball (z a) (1 / 2)) ∩
        h ⁻¹' Iio (h (a, a) + 1), inter_mem (prod_mem_nhds (inter_mem hU hz) (inter_mem hU hz)) hh1,
        h (a, a) + 1, ?_⟩
      rintro ⟨x, y⟩ ⟨⟨⟨hxU, hxz⟩, ⟨hyU, hyz⟩⟩, hxy⟩ hne
      simp only [mem_preimage, mem_ball, dist_eq_norm, mem_Iio] at hxz hyz hxy
      simp only [hf]
      rw [hsplit x hxU y hyU hne]
      have hd : ‖z x - z y‖ ≤ 1 := by
        calc ‖z x - z y‖ = ‖(z x - z a) - (z y - z a)‖ := by ring_nf
          _ ≤ ‖z x - z a‖ + ‖z y - z a‖ := norm_sub_le _ _
          _ ≤ 1 := by linarith
      have hl : Real.log ‖z x - z y‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hd
      linarith
    · have hopen : IsOpen {x : Pt × Pt | x.1 ≠ x.2} := isOpen_ne_fun continuous_fst continuous_snd
      have hmem : (a, b) ∈ {x : Pt × Pt | x.1 ≠ x.2} := hab
      have hc : ContinuousAt f (a, b) := hoff.continuousAt (hopen.mem_nhds hmem)
      refine ⟨f ⁻¹' Iio (f (a, b) + 1), hc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
        f (a, b) + 1, fun x hx _ => le_of_lt hx⟩
  obtain ⟨M, hM⟩ := key
  exact ⟨M, fun p q hpq => hM (p, q) (mem_univ _) hpq⟩

/-- `K_n(P, ·) ∈ L²(μ_A)`. -/
theorem faltingsT2_kernel_memLp (n : ℕ) (p : Pt) :
    MemLp (fun y => ((Kr n p y : ℝ) : ℂ)) 2 μA := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hKm : AEStronglyMeasurable (fun y => ((Kr n p y : ℝ) : ℂ)) μA :=
    (Complex.measurable_ofReal.comp
      (arakelovSmoothingKernel_measurable C σ hSmooth P A n p)).aestronglyMeasurable
  exact MemLp.of_bound hKm _ (Eventually.of_forall fun y => by
    rw [Complex.norm_real]; exact arakelovClaim_kernel_norm_le C σ hSmooth P A n p y)

/-- `K_n(P, ·)` as an element of `L²(μ_A)`. -/
def faltingsT2KernelL2 (n : ℕ) (p : Pt) :
    Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
  (faltingsT2_kernel_memLp C σ hSmooth P A n p).toLp

/-- **`g̃_n(P, Q) = re⟪K_n(P, ·), 𝒢 K_n(Q, ·)⟫`.** -/
theorem faltingsT2_smoothed_eq_inner (n : ℕ) (p q : Pt) :
    (∫ x, ∫ y, Kr n p x * (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y ∂μA
        ∂μA) =
      (⟪faltingsT2KernelL2 C σ hSmooth P A n p,
        𝒢 (faltingsT2KernelL2 C σ hSmooth P A n q)⟫_ℂ).re := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set v := faltingsT2KernelL2 C σ hSmooth P A n p
  set w := faltingsT2KernelL2 C σ hSmooth P A n q
  have hv : (v : Pt → ℂ) =ᵐ[μA] fun y => ((Kr n p y : ℝ) : ℂ) :=
    (faltingsT2_kernel_memLp C σ hSmooth P A n p).coeFn_toLp
  have hw : (w : Pt → ℂ) =ᵐ[μA] fun y => ((Kr n q y : ℝ) : ℂ) :=
    (faltingsT2_kernel_memLp C σ hSmooth P A n q).coeFn_toLp
  rw [arakelovClaim_double_eq C σ hSmooth P A hConnected n p q,
    MeasureTheory.L2.inner_def]
  have hint := L2.integrable_inner (𝕜 := ℂ) v (𝒢 w)
  rw [← RCLike.re_to_complex, ← integral_re hint]
  refine integral_congr_ae ?_
  filter_upwards [hv, arakelovScalarGreenOperator_kernel_L2 C σ hSmooth P A hConnected w] with x hx hk
  rw [hx, hk, RCLike.inner_apply]
  have hFe : (fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y * w y) =ᵐ[μA]
      fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y * ((Kr n q y : ℝ) : ℂ) := by
    filter_upwards [hw] with y hy
    rw [hy]
  rw [integral_congr_ae hFe]
  have hKm : AEStronglyMeasurable (fun y => ((Kr n q y : ℝ) : ℂ)) μA :=
    (Complex.measurable_ofReal.comp
      (arakelovSmoothingKernel_measurable C σ hSmooth P A n q)).aestronglyMeasurable
  have hint2 : Integrable (fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y *
      ((Kr n q y : ℝ) : ℂ)) μA :=
    (arakelovClaim_green_integrable C σ hSmooth P A hConnected x).mul_bdd hKm
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real]; exact arakelovClaim_kernel_norm_le C σ hSmooth P A n q y)
  have hre : (∫ y, arakelovGreenKernel C σ hSmooth P A hConnected x y * ((Kr n q y : ℝ) : ℂ) ∂μA).re
      = arakelovClaimInner C σ hSmooth P A hConnected n q x := by
    rw [← RCLike.re_to_complex, ← integral_re hint2]
    simp only [arakelovClaimInner]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_mul_ofReal, hre, mul_comm]

/-- `‖K_n(P, ·)‖²_{L²} ≤ C (n+1)²` (from `∫ K_n(P, ·) = 1` and `K_n ≤ C (n+1)²`). -/
theorem faltingsT2_kernelL2_norm_sq_le (n : ℕ) (p : Pt) :
    ‖faltingsT2KernelL2 C σ hSmooth P A n p‖ ^ 2 ≤
      arakelovSmoothingBound C σ hSmooth P A * ((n : ℝ) + 1) ^ 2 := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set v := faltingsT2KernelL2 C σ hSmooth P A n p
  have hv : (v : Pt → ℂ) =ᵐ[μA] fun y => ((Kr n p y : ℝ) : ℂ) :=
    (faltingsT2_kernel_memLp C σ hSmooth P A n p).coeFn_toLp
  have h1 : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  have hint := L2.integrable_inner (𝕜 := ℂ) v v
  rw [h1, MeasureTheory.L2.inner_def, ← RCLike.re_to_complex, ← integral_re hint]
  have h2 : (fun x => RCLike.re (⟪(v : Pt → ℂ) x, (v : Pt → ℂ) x⟫_ℂ)) =ᵐ[μA]
      fun x => Kr n p x * Kr n p x := by
    filter_upwards [hv] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_mul_ofReal,
      Complex.ofReal_re]
  rw [integral_congr_ae h2]
  set B := arakelovSmoothingBound C σ hSmooth P A * ((n : ℝ) + 1) ^ 2
  have hK0 := arakelovSmoothingKernel_nonneg C σ hSmooth P A n p
  have hKB := arakelovSmoothingKernel_le C σ hSmooth P A n p
  have hKi : Integrable (Kr n p) μA :=
    (integrable_const B).mono' (arakelovSmoothingKernel_measurable C σ hSmooth P A n p).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hK0 y)]; exact hKB y)
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hK0 y) (hK0 y))
    (hKi.const_mul B) (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hKB y) (hK0 y))
  rw [integral_const_mul, arakelovSmoothingKernel_mass C σ hSmooth P A n p, mul_one] at hmono
  exact hmono

/-- **Theorem 2, the sup bound** (p. 399): for every `ε > 0` there is `C` such that
`Σ_k Σ_{l≠k} log G(P_k, P_l) ≤ ε r² + C r` for every `r` and all distinct `P₁, …, P_r ∈ X_σ`. -/
theorem faltingsT2_greenSum_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ (r : ℕ) (Q : Fin r → Pt), Function.Injective Q →
      (∑ k, ∑ l ∈ Finset.univ.erase k,
        Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l))) ≤
        ε * (r : ℝ) ^ 2 + Cε * r := by
  obtain ⟨M, hM⟩ := faltingsT2_logGreen_bddAbove C σ hSmooth P A hConnected
  set M' := max M 0
  have hM' : ∀ p q : Pt, p ≠ q →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤ M' :=
    fun p q h => (hM p q h).trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set ε' := min (ε / (1 + M')) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'M : ε' * (1 + M') ≤ ε := by
    have : ε' ≤ ε / (1 + M') := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  obtain ⟨N, hN⟩ := arakelovSmoothingClaim C σ hSmooth P A hConnected ε' M' hε'0 hM'
  obtain ⟨γ, hγ, -, hspec⟩ := arakelovGreenSmoothing_offDiagonal_le C σ hSmooth P A
  set Bn := arakelovSmoothingBound C σ hSmooth P A * ((N : ℝ) + 1) ^ 2
  refine ⟨(1 - ε') * (γ⁻¹ * Bn), fun r Q hQ => ?_⟩
  set v : Fin r → Lp ℂ 2 μA := fun k => faltingsT2KernelL2 C σ hSmooth P A N (Q k)
  set S : Fin r → Fin r → ℝ := fun k l => (⟪v k, 𝒢 (v l)⟫_ℂ).re
  have hpt : ∀ k, ∀ l ∈ Finset.univ.erase k,
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l)) ≤
        (1 - ε') * S k l + (ε' + ε' * M') := by
    intro k l hl
    have hne : Q k ≠ Q l := fun h => (Finset.ne_of_mem_erase hl) (hQ h).symm
    have h := hN N le_rfl (Q k) (Q l) hne
    have he := faltingsT2_smoothed_eq_inner C σ hSmooth P A hConnected N (Q k) (Q l)
    simp only [S, v]
    rw [← he]
    have : (arakelovSmoothingKernels C σ hSmooth P A).kernel = Kr := rfl
    rw [this] at h
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => Finset.sum_le_sum (hpt k)
  have hsplit : (∑ k : Fin r, ∑ l ∈ Finset.univ.erase k, ((1 - ε') * S k l + (ε' + ε' * M'))) =
      (∑ k : Fin r, ∑ l ∈ Finset.univ.erase k, (1 - ε') * S k l) +
        ∑ k : Fin r, ∑ _l ∈ Finset.univ.erase k, (ε' + ε' * M') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
  have hS : (∑ k, ∑ l ∈ Finset.univ.erase k, S k l) ≤ γ⁻¹ * ∑ k, ‖v k‖ ^ 2 := hspec r v
  have hv2 : (∑ k, ‖v k‖ ^ 2) ≤ r * Bn := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      faltingsT2_kernelL2_norm_sq_le C σ hSmooth P A N (Q k)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hc0 : 0 ≤ ε' + ε' * M' := by positivity
  have hconst : (∑ k : Fin r, ∑ _l ∈ Finset.univ.erase k, (ε' + ε' * M')) ≤
      (r : ℝ) ^ 2 * (ε' + ε' * M') := by
    calc (∑ k : Fin r, ∑ _l ∈ Finset.univ.erase k, (ε' + ε' * M'))
        ≤ ∑ k : Fin r, ∑ _l : Fin r, (ε' + ε' * M') :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ => hc0
      _ = (r : ℝ) ^ 2 * (ε' + ε' * M') := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1ε : 0 ≤ 1 - ε' := by linarith
  have hfirst : (1 - ε') * (∑ k, ∑ l ∈ Finset.univ.erase k, S k l) ≤
      (1 - ε') * (γ⁻¹ * Bn) * r := by
    have := mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hv2
      (inv_nonneg.mpr hγ.le))) h1ε
    linarith
  have hr2 : (r : ℝ) ^ 2 * (ε' + ε' * M') ≤ ε * (r : ℝ) ^ 2 := by
    have : ε' + ε' * M' = ε' * (1 + M') := by ring
    rw [this, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hε'M (sq_nonneg _)
  have hmul : (∑ k : Fin r, ∑ l ∈ Finset.univ.erase k, (1 - ε') * S k l) =
      (1 - ε') * ∑ k, ∑ l ∈ Finset.univ.erase k, S k l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  linarith

/-- **Theorem 2, product form**: `Π_{j≠k} G(P_j, P_k) ≤ exp(ε r² + C r)` for distinct points. -/
theorem faltingsT2_greenProduct_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ (r : ℕ) (Q : Fin r → Pt), Function.Injective Q →
      (∏ k, ∏ l ∈ Finset.univ.erase k,
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l)) ≤
        Real.exp (ε * (r : ℝ) ^ 2 + Cε * r) := by
  obtain ⟨Cε, h⟩ := faltingsT2_greenSum_le C σ hSmooth P A hConnected ε hε
  refine ⟨Cε, fun r Q hQ => ?_⟩
  have hpos : ∀ k, ∀ l ∈ Finset.univ.erase k,
      0 < complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l) := by
    intro k l hl
    have hne : Q k ≠ Q l := fun h => (Finset.ne_of_mem_erase hl) (hQ h).symm
    exact complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected (Q k) (Q l) hne.symm
  have heq : (∏ k, ∏ l ∈ Finset.univ.erase k,
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l)) =
      Real.exp (∑ k, ∑ l ∈ Finset.univ.erase k,
        Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Q k) (Q l))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun l hl => (Real.exp_log (hpos k l hl)).symm
  rw [heq]
  exact Real.exp_le_exp.mpr (h r Q hQ)

end Surface
end ArithCoh.Faltings.Theorem2
