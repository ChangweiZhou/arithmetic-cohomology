import FaltingsR08RealLevel
import Mathlib.Analysis.Matrix.LDL

/-! # The Corollary to Theorem 3: the frame Jacobian (generic part)

Linear algebra and measure theory for the corrected frame-Jacobian identity `hmap` of
`FaltingsR08XSigmaRealMapLevel` (rr/FaltingsR08RealLevel.lean), independent of the arithmetic
surface.

* **`frc_exists_orthonormalizer`**: for a positive definite matrix `S` over `𝕜 = ℝ, ℂ` there is
  `N` with `N S Nᴴ = 1` (LDL decomposition, rescaled). Used to produce an `L²`-orthonormal basis
  of `Γ(X_w, O(nD))` whose transition matrix to the GAGA image of a `K`-basis is real at a real
  place (the real form `Γ(X, O(nD)) ⊗_{K,w} ℝ` is then `ℝ^rk` in these coordinates).
* **`frc_euclideanComplex_ofLp_measurePreserving`**: `EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)` is
  measure preserving (Haar uniqueness, tested on the unit ball).
* **`frcTranspose`**, **`frcTranspose_measurePreserving`**: the coordinate change
  `(K ⊗ ℝ)^r = (Π_{w real} ℝ × Π_{w complex} ℂ)^r ≃ Π_{w real} ℝ^r × Π_{w complex} ℂ^r` is
  measure preserving for the Lebesgue measures (Haar uniqueness, tested on the unit cube).
* `frcFrame P`: the frame with place matrices `P w` (`x ↦ (P_w x_w)_w`, real parts at real places);
  **`frc_map_frame`**: `map (frcFrame P) (c • Leb) = c · (Π_w ‖det P_w‖^{m_w})⁻¹ • Leb`.
* **`frc_hmap`**: if the Haar density is `ρ = Π_w (‖det P_w‖ · √scale_w)^{m_w}`, then
  `map (frcFrame P) (ρ · 2^{r₂ r} · Leb) = (2^{r₂})^r · (Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w)`:
  the corrected `hmap` with the natural `κ = 2^{r₂}`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Module NumberField
open scoped BigOperators ComplexOrder Matrix Classical

namespace ArithCoh.Faltings.R08

/-! ### Orthonormalizing a positive definite Gram matrix -/

/-- **Orthonormalizer**: a positive definite `S` admits `N` with `N S Nᴴ = 1`. -/
theorem frc_exists_orthonormalizer {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {S : Matrix (Fin r) (Fin r) 𝕜} (hS : S.PosDef) :
    ∃ N : Matrix (Fin r) (Fin r) 𝕜, N * S * N.conjTranspose = 1 := by
  classical
  set L := LDL.lowerInv hS
  have hD := LDL.diag_eq_lowerInv_conj hS
  -- the diagonal entries are positive reals
  have hpos : ∀ i, 0 < RCLike.re (LDL.diagEntries hS i) ∧
      RCLike.im (LDL.diagEntries hS i) = 0 := by
    intro i
    have hLi : star (L i) ≠ 0 := by
      intro h0
      have hrow : L i = 0 := by simpa using congrArg star h0
      have hdet : L.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by
        simp [hrow]
      have := (Matrix.isUnit_det_of_invertible L)
      rw [hdet] at this
      exact not_isUnit_zero this
    have h := hS.dotProduct_mulVec_pos hLi
    have he : LDL.diagEntries hS i = star (star (L i)) ⬝ᵥ (S *ᵥ star (L i)) := by
      simp only [LDL.diagEntries, EuclideanSpace.inner_toLp_toLp, star_star]
      rw [dotProduct_comm]
    rw [he]
    exact ⟨RCLike.pos_iff.mp h |>.1, RCLike.pos_iff.mp h |>.2⟩
  let δ : Fin r → 𝕜 := fun i => ((Real.sqrt (RCLike.re (LDL.diagEntries hS i)))⁻¹ : ℝ)
  refine ⟨Matrix.diagonal δ * L, ?_⟩
  have hD' : L * S * L.conjTranspose = LDL.diag hS := hD.symm
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    show Matrix.diagonal δ * L * S * (L.conjTranspose * Matrix.diagonal (star δ)) =
      Matrix.diagonal δ * (L * S * L.conjTranspose) * Matrix.diagonal (star δ) by
      simp only [Matrix.mul_assoc], hD', LDL.diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    obtain ⟨hre, him⟩ := hpos i
    set d := RCLike.re (LDL.diagEntries hS i) with hdd
    have hd : LDL.diagEntries hS i = ((d : ℝ) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr him)).symm
    simp only [δ, Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal]
    rw [hd, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_one]
    congr 1
    simp only [RCLike.ofReal_re]
    have hs := Real.sqrt_pos.mpr hre
    have hsq := Real.mul_self_sqrt hre.le
    field_simp
    linarith
  · rfl

/-! ### Haar uniqueness on a test set -/

/-- Two additive Haar measures on a finite-dimensional real space that agree on one set of finite
positive measure are equal. -/
theorem frc_addHaar_eq_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ' μ : Measure E)
    [μ'.IsAddHaarMeasure] [μ.IsAddHaarMeasure] (s : Set E) (h : μ' s = μ s) (h0 : μ s ≠ 0)
    (htop : μ s ≠ ⊤) : μ' = μ := by
  have hsm := Measure.isAddLeftInvariant_eq_smul μ' μ
  rw [hsm] at h ⊢
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  have h1 : ((Measure.addHaarScalarFactor μ' μ : NNReal) : ENNReal) = 1 := by
    have h' : ((Measure.addHaarScalarFactor μ' μ : NNReal) : ENNReal) * μ s = 1 * μ s := by
      rw [one_mul]; exact h
    exact (ENNReal.mul_left_inj h0 htop).mp h'
  rw [ENNReal.smul_def, h1, one_smul]

/-! ### `EuclideanSpace ℂ (Fin r)` and `Fin r → ℂ` -/

theorem frc_finrank_euclideanComplex (r : ℕ) :
    finrank ℝ (EuclideanSpace ℂ (Fin r)) = 2 * r := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin r)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- **`EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)` preserves Lebesgue measure.** -/
theorem frc_euclideanComplex_ofLp_measurePreserving {r : ℕ} (hr : 0 < r) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)) volume volume := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nontrivial (EuclideanSpace ℂ (Fin r)) := by
    have : finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := finrank_euclideanSpace_fin
    exact Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  let e : EuclideanSpace ℂ (Fin r) ≃L[ℝ] (Fin r → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℂ)).toContinuousLinearEquiv
  have he : (e : EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)) = WithLp.ofLp := rfl
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)) := by
    rw [← he]; exact e.continuous.measurable
  refine ⟨hm, ?_⟩
  haveI : (Measure.map (WithLp.ofLp : EuclideanSpace ℂ (Fin r) → (Fin r → ℂ))
      volume).IsAddHaarMeasure := by
    rw [← he]; exact e.isAddHaarMeasure_map volume
  set s : Set (Fin r → ℂ) := {x | (∑ i, ‖x i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1} with hs
  have hsm : MeasurableSet s := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    refine Continuous.rpow_const (continuous_finset_sum _ fun i _ =>
      (continuous_norm.comp (continuous_apply i)).rpow_const fun _ => Or.inr (by norm_num))
      fun _ => Or.inr (by norm_num)
  have hpre : (WithLp.ofLp : EuclideanSpace ℂ (Fin r) → (Fin r → ℂ)) ⁻¹' s =
      closedBall (0 : EuclideanSpace ℂ (Fin r)) 1 := by
    ext z
    simp only [hs, mem_preimage, mem_setOf_eq, mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq]
    rw [← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  have hball : volume (closedBall (0 : EuclideanSpace ℂ (Fin r)) 1) =
      ENNReal.ofReal (Real.pi ^ r / (r.factorial : ℝ)) := by
    rw [InnerProductSpace.volume_closedBall_of_dim_even (frc_finrank_euclideanComplex r),
      ENNReal.ofReal_one, one_pow, one_mul]
  have hvs : volume s = ENNReal.ofReal (Real.pi ^ r / (r.factorial : ℝ)) := by
    rw [hs, Complex.volume_sum_rpow_le (Fin r) (by norm_num : (1 : ℝ) ≤ 2) 1, ENNReal.ofReal_one, one_pow,
      one_mul, Fintype.card_fin]
    congr 1
    rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
      show 2 * (r : ℝ) / 2 + 1 = (r : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  refine frc_addHaar_eq_of_eq _ volume s ?_ ?_ ?_
  · rw [Measure.map_apply hm hsm, hpre, hball, hvs]
  · rw [hvs]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  · rw [hvs]; exact ENNReal.ofReal_ne_top

/-! ### The coordinate change `(K ⊗ ℝ)^r ≃ Π_{w real} ℝ^r × Π_{w complex} ℂ^r` -/

section Transpose
variable (K : Type) [Field K] [NumberField K]

/-- The coordinate change `(K ⊗ ℝ)^r = (Π_{w real} ℝ × Π_{w complex} ℂ)^r ≃ Π_{w real} ℝ^r ×
Π_{w complex} ℂ^r`. -/
def frcTranspose (r : ℕ) :
    (Fin r → mixedEmbedding.mixedSpace K) ≃ₗ[ℝ] FrrR08RealTarget K r where
  toFun x := (fun w => WithLp.toLp 2 (fun i => (x i).1 w),
    fun w => WithLp.toLp 2 (fun i => (x i).2 w))
  invFun y := fun i => (fun w => y.1 w i, fun w => y.2 w i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lebesgue measure on `Π_{w real} ℝ^r × Π_{w complex} ℂ^r`. -/
def frcLeb (r : ℕ) : Measure (FrrR08RealTarget K r) :=
  (Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} =>
      (volume : Measure (EuclideanSpace ℝ (Fin r)))).prod
    (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} =>
      (volume : Measure (EuclideanSpace ℂ (Fin r))))

instance frcLeb_isAddHaar (r : ℕ) : (frcLeb K r).IsAddHaarMeasure := by
  haveI : (Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} =>
      (volume : Measure (EuclideanSpace ℝ (Fin r)))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  haveI : (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} =>
      (volume : Measure (EuclideanSpace ℂ (Fin r)))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  unfold frcLeb
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem frcTranspose_apply_fst {r : ℕ} (x : Fin r → mixedEmbedding.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsReal}) (i : Fin r) :
    (frcTranspose K r x).1 w i = (x i).1 w := rfl

theorem frcTranspose_apply_snd {r : ℕ} (x : Fin r → mixedEmbedding.mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (i : Fin r) :
    (frcTranspose K r x).2 w i = (x i).2 w := rfl

/-- The unit square `[0,1] + i[0,1]` of `ℂ`. -/
def frcUnitSquare : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

theorem frcUnitSquare_measurableSet : MeasurableSet frcUnitSquare :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem frcUnitSquare_volume : volume frcUnitSquare = 1 := by
  rw [frcUnitSquare, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]

theorem frc_volume_cube {ι : Type*} [Fintype ι] :
    volume (univ.pi fun _ : ι => Icc (0 : ℝ) 1) = 1 := by
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem frc_volume_squares {ι : Type*} [Fintype ι] :
    volume (univ.pi fun _ : ι => frcUnitSquare) = 1 := by
  rw [volume_pi_pi]
  simp [frcUnitSquare_volume]

/-- **The coordinate change preserves Lebesgue measure.** -/
theorem frcTranspose_measurePreserving {r : ℕ} (hr : 0 < r) :
    MeasurePreserving (frcTranspose K r) volume (frcLeb K r) := by
  let e : (Fin r → mixedEmbedding.mixedSpace K) ≃L[ℝ] FrrR08RealTarget K r :=
    (frcTranspose K r).toContinuousLinearEquiv
  have he : (e : (Fin r → mixedEmbedding.mixedSpace K) → FrrR08RealTarget K r) =
      frcTranspose K r := rfl
  have hm : Measurable (frcTranspose K r) := by rw [← he]; exact e.continuous.measurable
  refine ⟨hm, ?_⟩
  haveI : (Measure.map (frcTranspose K r) volume).IsAddHaarMeasure := by
    rw [← he]; exact e.isAddHaarMeasure_map volume
  set T₀ : Set (FrrR08RealTarget K r) :=
    (univ.pi fun _ => WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin r => Icc (0 : ℝ) 1)) ×ˢ
      (univ.pi fun _ => WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin r => frcUnitSquare)) with hT₀
  have hT₀m : MeasurableSet T₀ := by
    refine MeasurableSet.prod (MeasurableSet.univ_pi fun _ => ?_)
      (MeasurableSet.univ_pi fun _ => ?_)
    · exact (PiLp.volume_preserving_ofLp (Fin r)).measurable
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    · exact (frc_euclideanComplex_ofLp_measurePreserving hr).measurable
        (MeasurableSet.univ_pi fun _ => frcUnitSquare_measurableSet)
  have hpre : frcTranspose K r ⁻¹' T₀ =
      univ.pi fun _ : Fin r => (univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ (univ.pi fun _ => frcUnitSquare) := by
    ext x
    simp only [hT₀, mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨fun w => h1 w i, fun w => h2 w i⟩
    · intro h
      exact ⟨fun w i => (h i).1 w, fun w i => (h i).2 w⟩
  have hvT : frcLeb K r T₀ = 1 := by
    rw [hT₀, frcLeb, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have h1 : ∀ w : {w : InfinitePlace K // w.IsReal},
        volume (WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin r => Icc (0 : ℝ) 1) :
          Set (EuclideanSpace ℝ (Fin r))) = 1 := fun _ => by
      rw [(PiLp.volume_preserving_ofLp (Fin r)).measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, frc_volume_cube]
    have h2 : ∀ w : {w : InfinitePlace K // w.IsComplex},
        volume (WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin r => frcUnitSquare) :
          Set (EuclideanSpace ℂ (Fin r))) = 1 := fun _ => by
      rw [(frc_euclideanComplex_ofLp_measurePreserving hr).measure_preimage
        (MeasurableSet.univ_pi fun _ => frcUnitSquare_measurableSet).nullMeasurableSet,
        frc_volume_squares]
    rw [Finset.prod_eq_one fun w _ => h1 w, Finset.prod_eq_one fun w _ => h2 w, mul_one]
  have hvB : volume (univ.pi fun _ : Fin r =>
      (univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ (univ.pi fun _ => frcUnitSquare) :
        Set (Fin r → mixedEmbedding.mixedSpace K)) = 1 := by
    rw [volume_pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, frc_volume_cube, frc_volume_squares, mul_one]
  refine frc_addHaar_eq_of_eq _ (frcLeb K r) T₀ ?_ ?_ ?_
  · rw [Measure.map_apply hm hT₀m, hpre, hvB, hvT]
  · rw [hvT]; exact one_ne_zero
  · rw [hvT]; exact ENNReal.one_ne_top

end Transpose

/-! ### Product of scaled measures -/

theorem frc_pi_smul {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    [∀ i, SigmaFinite (ENNReal.ofReal (a i) • μ i)] :
    Measure.pi (fun i => ENNReal.ofReal (a i) • μ i) =
      ENNReal.ofReal (∏ i, a i) • Measure.pi μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
    ENNReal.ofReal_prod_of_nonneg fun i _ => ha i, ← Finset.prod_mul_distrib]
  rfl

/-! ### The frame with place matrices `P w` -/

section Frame
variable {K : Type} [Field K] [NumberField K]

/-- The place-wise linear maps: `P_w` (real parts) on `ℝ^r` at a real place, `P_w` on `ℂ^r` at a
complex place. -/
def frcPlaceMap {r : ℕ} (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ) :
    FrrR08RealTarget K r →ₗ[ℝ] FrrR08RealTarget K r :=
  LinearMap.prodMap
    (LinearMap.pi fun w : {w : InfinitePlace K // w.IsReal} =>
      Matrix.toEuclideanLin ((P w.1).map Complex.re) ∘ₗ LinearMap.proj w)
    (LinearMap.pi fun w : {w : InfinitePlace K // w.IsComplex} =>
      (Matrix.toEuclideanLin (P w.1)).restrictScalars ℝ ∘ₗ LinearMap.proj w)

/-- **The frame** `H⁰ ⊗ ℝ = (K ⊗ ℝ)^r → Π_{w real} ℝ^r × Π_{w complex} ℂ^r`, `x ↦ (P_w x_w)_w`. -/
def frcFrame {r : ℕ} (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ) :
    (Fin r → mixedEmbedding.mixedSpace K) →ₗ[ℝ] FrrR08RealTarget K r :=
  frcPlaceMap P ∘ₗ (frcTranspose K r).toLinearMap

theorem frcFrame_fst {r : ℕ} (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ)
    (x : Fin r → mixedEmbedding.mixedSpace K) (w : {w : InfinitePlace K // w.IsReal}) (i : Fin r) :
    (frcFrame P x).1 w i = ∑ j, (P w.1 i j).re * (x j).1 w := by
  simp [frcFrame, frcPlaceMap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    frcTranspose_apply_fst]

theorem frcFrame_snd {r : ℕ} (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ)
    (x : Fin r → mixedEmbedding.mixedSpace K) (w : {w : InfinitePlace K // w.IsComplex})
    (i : Fin r) :
    (frcFrame P x).2 w i = ∑ j, P w.1 i j * (x j).2 w := by
  simp [frcFrame, frcPlaceMap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    frcTranspose_apply_snd]

set_option linter.deprecated false in
theorem frc_det_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (M : Matrix (Fin r) (Fin r) 𝕜) :
    LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
  rw [Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin]

theorem frc_norm_det_of_real {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i j, (M i j).im = 0) :
    ‖M.det‖ = |(M.map Complex.re).det| := by
  have hM' : M = (M.map Complex.re).map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply]
    exact (Complex.ext rfl (by simp [hM i j]))
  have h := RingHom.map_det Complex.ofRealHom (M.map Complex.re)
  rw [RingHom.mapMatrix_apply] at h
  conv_lhs => rw [hM']
  change ‖((M.map Complex.re).map Complex.ofRealHom).det‖ = _
  rw [← h, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]

/-- `|det_ℝ|` of the place-wise maps: `Π_{w real} ‖det P_w‖ · Π_{w complex} ‖det P_w‖²`. -/
theorem frcPlaceMap_det {r : ℕ} (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ)
    (hPreal : ∀ w : InfinitePlace K, w.IsReal → ∀ i j, (P w i j).im = 0) :
    |LinearMap.det (frcPlaceMap P)| = ∏ w : InfinitePlace K, ‖(P w).det‖ ^ w.mult := by
  classical
  rw [frcPlaceMap, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  simp only [frc_det_toEuclideanLin, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
    ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [InfinitePlace.mult_isReal w, pow_one, frc_norm_det_of_real _ (hPreal w.1 w.2)]
  · refine Fintype.prod_equiv (Equiv.subtypeEquivRight
      (p := fun w : InfinitePlace K => w.IsComplex) (q := fun w : InfinitePlace K => ¬ w.IsReal)
      fun w => InfinitePlace.not_isReal_iff_isComplex.symm) _ _ fun w => ?_
    change |Complex.normSq (P w.1).det| = ‖(P w.1).det‖ ^ w.1.mult
    rw [InfinitePlace.mult_isComplex w, abs_of_nonneg (Complex.normSq_nonneg _),
      Complex.normSq_eq_norm_sq]

/-- **The frame pushes Lebesgue to Lebesgue times `(Π_w ‖det P_w‖^{m_w})⁻¹`.** -/
theorem frc_map_frame {r : ℕ} (hr : 0 < r) (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ)
    (hP : ∀ w, (P w).det ≠ 0)
    (hPreal : ∀ w : InfinitePlace K, w.IsReal → ∀ i j, (P w i j).im = 0) (c : ENNReal) :
    Measure.map (frcFrame P) (c • volume) =
      (c * ENNReal.ofReal (∏ w : InfinitePlace K, ‖(P w).det‖ ^ w.mult)⁻¹) • frcLeb K r := by
  have hdpos : 0 < ∏ w : InfinitePlace K, ‖(P w).det‖ ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (hP w)) _
  have hdet : LinearMap.det (frcPlaceMap P) ≠ 0 := by
    intro h0
    have := frcPlaceMap_det P hPreal
    rw [h0, abs_zero] at this
    exact hdpos.ne' this.symm
  have hT := (frcTranspose_measurePreserving K hr)
  have hpm : Measurable (frcPlaceMap P) :=
    (LinearMap.continuous_of_finiteDimensional (frcPlaceMap P)).measurable
  rw [frcFrame, LinearMap.coe_comp, LinearEquiv.coe_coe, ← Measure.map_map hpm hT.measurable,
    Measure.map_smul, hT.map_eq, Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
    smul_smul, abs_inv, frcPlaceMap_det P hPreal, mul_comm]

/-- **The corrected `hmap` for the frame of place matrices `P w`** (`κ = 2^{r₂}`): if the Haar
density is `ρ = Π_w (‖det P_w‖ · √scale_w)^{m_w}`, then the frame pushes
`ρ · 2^{r₂ r} · Leb` to `(2^{r₂})^r · (Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w)`. -/
theorem frc_hmap {Y : InfinitePlace K → Type*} [∀ w, MeasurableSpace (Y w)]
    {μ : ∀ w, Measure (Y w)} [∀ w, IsFiniteMeasure (μ w)] {G : ∀ w, Y w → Y w → ℝ}
    (hG : ∀ w x y, x ≠ y → 0 < G w x y) {r : ℕ} (hr : 0 < r)
    (S : ∀ w, ArithCoh.Faltings.Theorem2.FaltingsT2VolumeData (μ w) (G w) r)
    (P : InfinitePlace K → Matrix (Fin r) (Fin r) ℂ) (hP : ∀ w, (P w).det ≠ 0)
    (hPreal : ∀ w : InfinitePlace K, w.IsReal → ∀ i j, (P w i j).im = 0) {ρ : ℝ}
    (hρ : ρ = ∏ w : InfinitePlace K, (‖(P w).det‖ * Real.sqrt (S w).scale) ^ w.mult) :
    Measure.map (frcFrame P) (ENNReal.ofReal ρ •
        ENNReal.ofReal ((2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K * r)) • volume) =
      ENNReal.ofReal (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) ^ r) •
        frrR08RealProductMeasure S := by
  classical
  have hs : ∀ w, 0 < (S w).scale := fun w => (S w).scale_pos (hG w)
  haveI := fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol_isAddHaar (hG w.1)
  haveI := fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol_isAddHaar (hG w.1)
  -- the target measure as a multiple of Lebesgue
  have hprod : frrR08RealProductMeasure S =
      ENNReal.ofReal ((∏ w : {w : InfinitePlace K // w.IsReal}, Real.sqrt (S w.1).scale) *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, (S w.1).scale) • frcLeb K r := by
    have h1 : (Measure.pi fun w : {w : InfinitePlace K // w.IsReal} => (S w.1).realVol) =
        ENNReal.ofReal (∏ w : {w : InfinitePlace K // w.IsReal}, Real.sqrt (S w.1).scale) •
          Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} =>
            (volume : Measure (EuclideanSpace ℝ (Fin r))) := by
      refine Measure.pi_eq fun s _ => ?_
      rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.sqrt_nonneg _, ← Finset.prod_mul_distrib]
      rfl
    have h2 : (Measure.pi fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).vol) =
        ENNReal.ofReal (∏ w : {w : InfinitePlace K // w.IsComplex}, (S w.1).scale) •
          Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} =>
            (volume : Measure (EuclideanSpace ℂ (Fin r))) := by
      refine Measure.pi_eq fun s _ => ?_
      rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
        ENNReal.ofReal_prod_of_nonneg fun w _ => (hs w.1).le, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [(S w.1).vol_eq, Measure.smul_apply, smul_eq_mul]
    rw [frrR08RealProductMeasure, h1, h2, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)]
    rfl
  rw [smul_smul, frc_map_frame hr P hP hPreal, hprod, smul_smul]
  congr 1
  have hd : 0 < ∏ w : InfinitePlace K, ‖(P w).det‖ ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (hP w)) _
  have hρ' : ρ = (∏ w : InfinitePlace K, ‖(P w).det‖ ^ w.mult) *
      ((∏ w : {w : InfinitePlace K // w.IsReal}, Real.sqrt (S w.1).scale) *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, (S w.1).scale) := by
    rw [hρ, ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal),
      ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal)
        (fun w => ‖(P w).det‖ ^ w.mult)]
    have hc : ∏ w : {w : InfinitePlace K // ¬ w.IsReal},
        (‖(P w.1).det‖ * Real.sqrt (S w.1).scale) ^ w.1.mult =
        (∏ w : {w : InfinitePlace K // ¬ w.IsReal}, ‖(P w.1).det‖ ^ w.1.mult) *
          ∏ w : {w : InfinitePlace K // w.IsComplex}, (S w.1).scale := by
      rw [← Fintype.prod_equiv (Equiv.subtypeEquivRight
        (p := fun w : InfinitePlace K => ¬ w.IsReal) (q := fun w : InfinitePlace K => w.IsComplex)
        fun w => InfinitePlace.not_isReal_iff_isComplex)
        (fun w : {w : InfinitePlace K // ¬ w.IsReal} => (S w.1).scale)
        (fun w : {w : InfinitePlace K // w.IsComplex} => (S w.1).scale) fun _ => rfl,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [InfinitePlace.mult, if_neg w.2, mul_pow, Real.sq_sqrt (hs w.1).le]
    have hr' : ∏ w : {w : InfinitePlace K // w.IsReal},
        (‖(P w.1).det‖ * Real.sqrt (S w.1).scale) ^ w.1.mult =
        (∏ w : {w : InfinitePlace K // w.IsReal}, ‖(P w.1).det‖ ^ w.1.mult) *
          ∏ w : {w : InfinitePlace K // w.IsReal}, Real.sqrt (S w.1).scale := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [InfinitePlace.mult_isReal w, pow_one, pow_one]
    rw [hc, hr']
    ring
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; exact Finset.prod_nonneg fun w _ => pow_nonneg (by positivity) _
  have hq0 : (0 : ℝ) ≤ (∏ w : {w : InfinitePlace K // w.IsReal}, Real.sqrt (S w.1).scale) *
      ∏ w : {w : InfinitePlace K // w.IsComplex}, (S w.1).scale :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun w _ => (hs w.1).le)
  rw [← ENNReal.ofReal_mul hρ0, ← ENNReal.ofReal_mul (mul_nonneg hρ0 (by positivity)),
    ← ENNReal.ofReal_mul (by positivity), ← pow_mul, mul_comm (InfinitePlace.nrComplexPlaces K) r]
  congr 1
  rw [hρ']
  field_simp

end Frame

end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.R08.frc_exists_orthonormalizer
#print axioms ArithCoh.Faltings.R08.frc_euclideanComplex_ofLp_measurePreserving
#print axioms ArithCoh.Faltings.R08.frcTranspose_measurePreserving
#print axioms ArithCoh.Faltings.R08.frc_map_frame
#print axioms ArithCoh.Faltings.R08.frc_hmap
