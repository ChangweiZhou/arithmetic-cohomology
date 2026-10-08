import RequestProject.Parshin.PrymKernelComparison.QuotientMetric
import RequestProject.Parshin.PrymSeparating.SchurDeterminant
import RequestProject.Parshin.PrymGramMetricAdapter.DeterminantNorm
import RequestProject.Parshin.PrymArakelovSeparating.LocalBudget
import RequestProject.Parshin.PrymOneNodeMetric.Limits

/-! The induced kernel metric and the quotient metric are compared in an
actual kernel-first source frame. The kernel Gram is a pullback along the
kernel inclusion, and the Schur Gram is a pullback along the orthogonal lift.
The determinant isometry is a matrix conclusion. The one-node logarithmic
law consumes upstream source and quotient profiles and retains simultaneous
source/kernel determinant-frame changes, including the factor `t^24`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped ComplexOrder
open Filter Topology Matrix

namespace ArithCoh.Parshin.PrymOneNodeRealization

open PrymSeparating PrymGramMetricAdapter PrymOneNodeMetric PrymArakelovSeparating

variable {k r : ℕ}

/-- Inclusion of the first coordinates in an actual kernel-first frame. -/
def kernelInclusion : Matrix (Fin k ⊕ Fin r) (Fin k) ℂ := Matrix.fromRows 1 0

theorem targetProjection_mulVec (x : Fin k ⊕ Fin r → ℂ) :
    targetProjection *ᵥ x = fun j : Fin r => x (Sum.inr j) := by
  simp [targetProjection, Matrix.fromCols_mulVec, Function.comp_def]

theorem kernelInclusion_mulVec (x : Fin k → ℂ) :
    (kernelInclusion (r := r)) *ᵥ x = Sum.elim x 0 := by
  simp [kernelInclusion]

theorem kernelInclusion_injective :
    Function.Injective (kernelInclusion (k := k) (r := r)).mulVec := by
  intro x y h
  rw [kernelInclusion_mulVec, kernelInclusion_mulVec] at h
  exact funext (fun i => congrFun h (Sum.inl i))

/-- Coordinate realization of the actual projection kernel. -/
def kernelCoordinateEquiv : (Fin k → ℂ) ≃ₗ[ℂ]
    LinearMap.ker (Matrix.toLin' (targetProjection (k := k) (r := r))) where
  toFun x := ⟨Sum.elim x 0, by
    change targetProjection *ᵥ Sum.elim x 0 = 0
    rw [targetProjection_mulVec]
    rfl⟩
  invFun x i := x.val (Sum.inl i)
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      have h := x.property
      change targetProjection *ᵥ x.val = 0 at h
      rw [targetProjection_mulVec] at h
      exact (congrFun h j).symm
  map_add' x y := by apply Subtype.ext; funext i; cases i <;> simp
  map_smul' a x := by apply Subtype.ext; funext i; cases i <;> simp

/-- The projection kernel has its actual rank from the constructed coordinate
equivalence, rather than from an assigned kernel-rank premise. -/
theorem projection_kernel_finrank :
    Module.finrank ℂ
      (LinearMap.ker (Matrix.toLin' (targetProjection (k := k) (r := r)))) = k := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    (kernelCoordinateEquiv (k := k) (r := r)).finrank_eq.symm

theorem one_node_projection_kernel_finrank :
    Module.finrank ℂ
      (LinearMap.ker (Matrix.toLin' (targetProjection (k := 183) (r := 6)))) = 183 :=
  projection_kernel_finrank

/-- An invertible actual adapted source frame transports the projection
kernel to the original multiplication kernel. -/
def adaptedKernelEquiv (A : Matrix (Fin r) (Fin k ⊕ Fin r) ℂ)
    (U : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ)
    (hU : IsUnit U) (hAU : A * U = targetProjection) :
    LinearMap.ker (Matrix.toLin' (targetProjection (k := k) (r := r))) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' A) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hPU : targetProjection * U⁻¹ = A := by
    rw [← hAU, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hdet, Matrix.mul_one]
  exact
    { toFun := fun x => ⟨U *ᵥ x.val, by
        change A *ᵥ (U *ᵥ x.val) = 0
        rw [Matrix.mulVec_mulVec, hAU]
        exact x.property⟩
      invFun := fun y => ⟨U⁻¹ *ᵥ y.val, by
        change targetProjection *ᵥ (U⁻¹ *ᵥ y.val) = 0
        rw [Matrix.mulVec_mulVec, hPU]
        exact y.property⟩
      left_inv := fun x => by
        apply Subtype.ext
        change U⁻¹ *ᵥ (U *ᵥ x.val) = x.val
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hdet, Matrix.one_mulVec]
      right_inv := fun y => by
        apply Subtype.ext
        change U *ᵥ (U⁻¹ *ᵥ y.val) = y.val
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hdet, Matrix.one_mulVec]
      map_add' := fun x y => by apply Subtype.ext; exact Matrix.mulVec_add U x.val y.val
      map_smul' := fun a x => by apply Subtype.ext; exact Matrix.mulVec_smul U a x.val }

/-- Rank of the actual multiplication kernel in an invertible adapted frame. -/
theorem adapted_map_kernel_finrank (A : Matrix (Fin r) (Fin k ⊕ Fin r) ℂ)
    (U : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ)
    (hU : IsUnit U) (hAU : A * U = targetProjection) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = k := by
  rw [← (adaptedKernelEquiv A U hU hAU).finrank_eq]
  exact projection_kernel_finrank

theorem one_node_actual_kernel_finrank
    (A : Matrix (Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (U : Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (hU : IsUnit U) (hAU : A * U = targetProjection) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = 183 :=
  adapted_map_kernel_finrank A U hU hAU

/-- An actual source-frame matrix which adapts a multiplication map to
projection identifies its kernel with the included first coordinates. -/
theorem adapted_map_kernel_coordinates
    (A : Matrix (Fin r) (Fin k ⊕ Fin r) ℂ)
    (U : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ)
    (hAU : A * U = targetProjection) (x : Fin k ⊕ Fin r → ℂ) :
    A *ᵥ (U *ᵥ x) = 0 ↔ ∃ v : Fin k → ℂ, x = kernelInclusion *ᵥ v := by
  rw [Matrix.mulVec_mulVec, hAU, targetProjection_mulVec]
  constructor
  · intro hx
    refine ⟨fun i => x (Sum.inl i), ?_⟩
    rw [kernelInclusion_mulVec]
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact congrFun hx j
  · rintro ⟨v, rfl⟩
    rw [kernelInclusion_mulVec]
    rfl

/-- The kernel Gram is the induced source Gram, rather than a norm defined
as source divided by quotient. -/
def inducedKernelGram (H : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ) :=
  (kernelInclusion (k := k) (r := r)).conjTranspose * H * kernelInclusion

theorem inducedKernelGram_adapted (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :
    inducedKernelGram (adaptedSourceGram K C T) = K := by
  simp [inducedKernelGram, kernelInclusion, adaptedSourceGram,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

theorem adapted_kernel_posDef (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) : K.PosDef := by
  rw [← inducedKernelGram_adapted K C T]
  exact hH.conjTranspose_mul_mul_same kernelInclusion_injective

/-- The computed lift subtracts the kernel component forced by orthogonality. -/
def schurOrthogonalLift (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) : Matrix (Fin k ⊕ Fin r) (Fin r) ℂ :=
  Matrix.fromRows (-(K⁻¹ * C)) 1

theorem schurOrthogonalLift_maps_to (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) :
    targetProjection (k := k) (r := r) * schurOrthogonalLift K C =
      (1 : Matrix (Fin r) (Fin r) ℂ) := by
  simp [targetProjection, schurOrthogonalLift, Matrix.fromCols_mul_fromRows]

theorem schurOrthogonalLift_injective (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) :
    Function.Injective (schurOrthogonalLift K C).mulVec := by
  intro x y h
  have hp := congrArg (fun v => targetProjection *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, schurOrthogonalLift_maps_to, Matrix.one_mulVec] using hp

theorem schurOrthogonalLift_normal (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) (hK : IsUnit K) :
    adaptedSourceGram K C T * schurOrthogonalLift K C =
      Matrix.fromRows 0 (schurQuotientGram K C T) := by
  have hKK := Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  simp [adaptedSourceGram, schurOrthogonalLift, schurQuotientGram,
    Matrix.fromBlocks_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, hKK,
    sub_eq_add_neg, add_comm]

/-- The Schur complement is the actual source Gram on the orthogonal lifts. -/
theorem schurOrthogonalLift_gram (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) (hK : IsUnit K) :
    (schurOrthogonalLift K C).conjTranspose * adaptedSourceGram K C T *
      schurOrthogonalLift K C = schurQuotientGram K C T := by
  rw [Matrix.mul_assoc, schurOrthogonalLift_normal K C T hK]
  simp [schurOrthogonalLift, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

theorem adapted_schur_posDef (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) : (schurQuotientGram K C T).PosDef := by
  have hK := adapted_kernel_posDef K C T hH
  rw [← schurOrthogonalLift_gram K C T hK.isUnit]
  exact hH.conjTranspose_mul_mul_same (schurOrthogonalLift_injective K C)

def gramEnergy {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (H *ᵥ x)).re

theorem gramEnergy_pythagoras {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (x z : ι → ℂ) (hz : star z ⬝ᵥ (H *ᵥ x) = 0) :
    gramEnergy H (x + z) = gramEnergy H x + gramEnergy H z := by
  have hcross : star x ⬝ᵥ (H *ᵥ z) = star (star z ⬝ᵥ (H *ᵥ x)) := by
    rw [star_dotProduct, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]
  rw [hz, star_zero] at hcross
  simp [gramEnergy, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hz, hcross]

theorem schurOrthogonalLift_energy (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hK : IsUnit K) (y : Fin r → ℂ) :
    gramEnergy (adaptedSourceGram K C T) (schurOrthogonalLift K C *ᵥ y) =
      gramEnergy (schurQuotientGram K C T) y := by
  unfold gramEnergy
  rw [Matrix.mulVec_mulVec, schurOrthogonalLift_normal K C T hK]
  simp [schurOrthogonalLift, Function.star_sumElim]

/-- The Schur metric is the actual least lift energy. Its minimizer and its
orthogonality are computed from the source; a quotient norm is not assigned. -/
theorem schur_quotient_energy_isLeast (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) (y : Fin r → ℂ) :
    IsLeast (gramEnergy (adaptedSourceGram K C T) ''
      {x : Fin k ⊕ Fin r → ℂ | targetProjection *ᵥ x = y})
        (gramEnergy (schurQuotientGram K C T) y) := by
  have hK := adapted_kernel_posDef K C T hH
  let l := schurOrthogonalLift K C *ᵥ y
  have hl : targetProjection *ᵥ l = y := by
    dsimp only [l]
    rw [Matrix.mulVec_mulVec, schurOrthogonalLift_maps_to, Matrix.one_mulVec]
  have henergy := schurOrthogonalLift_energy K C T hK.isUnit y
  constructor
  · exact ⟨l, hl, henergy⟩
  · rintro a ⟨x, hx, rfl⟩
    have hz : targetProjection *ᵥ (x - l) = 0 := by
      rw [Matrix.mulVec_sub, hx, hl, sub_self]
    have hnormal : adaptedSourceGram K C T *ᵥ l =
        targetProjection.conjTranspose *ᵥ (schurQuotientGram K C T *ᵥ y) := by
      dsimp only [l]
      rw [Matrix.mulVec_mulVec, schurOrthogonalLift_normal K C T hK.isUnit]
      simp [targetProjection, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    have ho : star (x - l) ⬝ᵥ (adaptedSourceGram K C T *ᵥ l) = 0 := by
      rw [hnormal, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hz]
      simp
    have he := gramEnergy_pythagoras _ hH.isHermitian l (x - l) ho
    have hn : 0 ≤ gramEnergy (adaptedSourceGram K C T) (x - l) :=
      (RCLike.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg (x - l))).1
    have hlx : l + (x - l) = x := by abel
    rw [hlx] at he
    change gramEnergy (schurQuotientGram K C T) y ≤ gramEnergy (adaptedSourceGram K C T) x
    change gramEnergy (adaptedSourceGram K C T) l = gramEnergy (schurQuotientGram K C T) y at henergy
    linarith

/-- The actual target projection's quotient cometric. -/
def adaptedQuotientCometric (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ) :=
  targetProjection * (adaptedSourceGram K C T)⁻¹ * targetProjection.conjTranspose

theorem adapted_quotient_norm (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) :
    determinantQuotientNorm (adaptedQuotientCometric K C T) =
      determinantNorm (schurQuotientGram K C T) := by
  have hK := adapted_kernel_posDef K C T hH
  have hS := adapted_schur_posDef K C T hH
  unfold adaptedQuotientCometric determinantQuotientNorm
  rw [projection_cometric_schur K C T hK.isUnit hS.isUnit, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv,
    determinant_eq_ofReal hS.isHermitian, ← Complex.ofReal_inv, Complex.ofReal_re,
    Real.sqrt_inv, inv_inv]
  rfl

/-- Concrete determinant isometry for the induced kernel and actual quotient
metrics. The factorization is derived from the source block Gram. -/
theorem adapted_kernel_determinant_isometry (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) :
    determinantNorm (adaptedSourceGram K C T) =
      determinantNorm (inducedKernelGram (adaptedSourceGram K C T)) *
        determinantQuotientNorm (adaptedQuotientCometric K C T) := by
  have hK := adapted_kernel_posDef K C T hH
  have hi := determinant_im_eq_zero hK.isHermitian
  have hd := congrArg Complex.re (adapted_source_determinant K C T hK.isUnit)
  simp only [Complex.mul_re, hi, zero_mul, sub_zero] at hd
  rw [inducedKernelGram_adapted, adapted_quotient_norm K C T hH]
  simp only [determinantNorm_eq_sqrt]
  rw [hd, Real.sqrt_mul (determinantReal_pos hK).le]

theorem adapted_kernel_log_isometry (K : Matrix (Fin k) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin r) ℂ) (T : Matrix (Fin r) (Fin r) ℂ)
    (hH : (adaptedSourceGram K C T).PosDef) :
    Real.log (determinantNorm K) =
      Real.log (determinantNorm (adaptedSourceGram K C T)) -
        Real.log (determinantQuotientNorm (adaptedQuotientCometric K C T)) := by
  have hK := adapted_kernel_posDef K C T hH
  have hS := adapted_schur_posDef K C T hH
  have he := adapted_kernel_determinant_isometry K C T hH
  rw [inducedKernelGram_adapted] at he
  rw [he, Real.log_mul (determinantNorm_ne_zero hK)
    (by rw [adapted_quotient_norm K C T hH]; exact determinantNorm_ne_zero hS)]
  ring

/-- The exponent 45 is computed from the actual normalized source Gram and
the determinant of its weight normalizer. The exponent 90 in `hDdet` is the
sum of source weights, proved by the 129/30/30 census upstream. -/
theorem source_log_expansion_of_normalized_gram {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (hL : Tendsto L l atTop)
    (G D : X → Matrix ι ι ℂ) (Ginf : Matrix ι ι ℂ)
    (hG : ∀ᶠ x in l, (G x).PosDef) (hinf : Ginf.PosDef)
    (hDdet : ∀ᶠ x in l, (D x).det = ((Real.sqrt (L x) : ℂ) ^ 90)⁻¹)
    (hlim : Tendsto (fun x => basisCongruence (G x) (D x)) l (𝓝 Ginf)) :
    LogExpansion l L (fun x => Real.log (determinantNorm (G x))) 0 45 := by
  have hdet : Tendsto (fun x => (basisCongruence (G x) (D x)).det.re) l
      (𝓝 Ginf.det.re) :=
    (Complex.continuous_re.tendsto _).comp
      ((continuous_id.matrix_det.tendsto Ginf).comp hlim)
  have hlog := (Real.continuousAt_log (determinantReal_pos hinf).ne').tendsto.comp hdet
  apply logExpansion_of_remainder_limit (r := (1 / 2 : ℝ) * Real.log Ginf.det.re)
  apply ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog).congr'
  filter_upwards [hG, hDdet, hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hdet.eventually (eventually_gt_nhds (determinantReal_pos hinf))] with x hx hd hpos hnorm
  have hdne : (D x).det ≠ 0 := by
    rw [hd]
    exact inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr hpos).ne'))
  have he := determinantLogNorm_congruence hx (D x) hdne
  have hdnorm : ‖(D x).det‖ = ((Real.sqrt (L x)) ^ 90)⁻¹ := by
    rw [hd, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.log (determinantNorm (basisCongruence (G x) (D x))) =
    Real.log ‖(D x).det‖ + Real.log (determinantNorm (G x)) at he
  rw [hdnorm, Real.log_inv, Real.log_pow, Real.log_sqrt hpos.le] at he
  rw [determinantNorm_eq_sqrt, Real.log_sqrt hnorm.le] at he
  norm_num at he
  simp only [zero_mul, sub_zero, determinantNorm_eq_sqrt, Function.comp_apply]
  linarith

/-- Passing to a convergent nonvanishing adapted source frame retains its
actual determinant factor, which has a bounded logarithm. -/
theorem source_log_expansion_under_frame {X ι : Type*} {l : Filter X}
    [Fintype ι] [DecidableEq ι] (L : X → ℝ) (G U : X → Matrix ι ι ℂ)
    (Uinf : Matrix ι ι ℂ) (hUinf : Uinf.det ≠ 0)
    (hU : Tendsto U l (𝓝 Uinf)) (hG : ∀ᶠ x in l, (G x).PosDef)
    (hs : LogExpansion l L (fun x => Real.log (determinantNorm (G x))) 0 45) :
    LogExpansion l L
      (fun x => Real.log (determinantNorm (basisCongruence (G x) (U x)))) 0 45 := by
  have hd : Tendsto (fun x => (U x).det) l (𝓝 Uinf.det) :=
    (continuous_id.matrix_det.tendsto Uinf).comp hU
  have hnorm := hd.norm
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hUinf)).tendsto.comp hnorm
  have hf : LogExpansion l L (fun x => Real.log ‖(U x).det‖) 0 0 := by
    apply logExpansion_of_remainder_limit (r := Real.log ‖Uinf.det‖)
    simpa only [zero_mul, sub_zero] using hlog
  have he := logExpansion_add hf hs
  norm_num at he
  obtain ⟨B, hB, he⟩ := he
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hG, hd.eventually_ne hUinf] with x hx hpos hne
  have hn := determinantLogNorm_congruence hpos (U x) hne
  change Real.log (determinantNorm (basisCongruence (G x) (U x))) =
    Real.log ‖(U x).det‖ + Real.log (determinantNorm (G x)) at hn
  simpa only [hn] using hx

/-- Source exponent 45 minus the produced quotient exponent 1 gives 44 in
the actual induced kernel. No kernel comparison or expansion is an input. -/
theorem one_node_kernel_log_expansion {X : Type*} {l : Filter X}
    (L : X → ℝ) (K : X → Matrix (Fin 183) (Fin 183) ℂ)
    (C : X → Matrix (Fin 183) (Fin 6) ℂ) (T : X → Matrix (Fin 6) (Fin 6) ℂ)
    (hH : ∀ᶠ x in l, (adaptedSourceGram (K x) (C x) (T x)).PosDef)
    (hsource : LogExpansion l L
      (fun x => Real.log (determinantNorm (adaptedSourceGram (K x) (C x) (T x)))) 0 45)
    (hquotient : LogExpansion l L
      (fun x => Real.log (determinantQuotientNorm (adaptedQuotientCometric (K x) (C x) (T x))))
      0 1) :
    LogExpansion l L (fun x => Real.log (determinantNorm (K x))) 0 44 := by
  have h := logExpansion_sub hsource hquotient
  norm_num at h
  obtain ⟨B, hB, he⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hH] with x hx hpos
  simpa only [adapted_kernel_log_isometry (K x) (C x) (T x) hpos] using hx

/-- A logarithmic kernel expansion is sublinear in the archimedean collar
length. This is an eventual local estimate, not a finite nodal-mass estimate. -/
theorem one_node_kernel_sublinear_lower {X : Type*} {l : Filter X}
    (L f : X → ℝ) (hL : Tendsto L l atTop) (hf : LogExpansion l L f 0 44)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in l, -eps * L x - B ≤ -f x := by
  have hr := logExpansion_ratio hL hf
  refine ⟨0, le_rfl, ?_⟩
  filter_upwards [hr.eventually (eventually_lt_nhds heps),
    hL.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hpos
  have he := (div_lt_iff₀ hpos).mp hx
  linarith

/-- Integrated producer from actual normalized source Gram and quotient
cometric limits. Both logarithmic exponents are derived before the induced
kernel comparison is applied. -/
theorem one_node_kernel_from_matrix_limits {X : Type*} {l : Filter X}
    (L : X → ℝ) (hL : Tendsto L l atTop)
    (K : X → Matrix (Fin 183) (Fin 183) ℂ)
    (C : X → Matrix (Fin 183) (Fin 6) ℂ) (T : X → Matrix (Fin 6) (Fin 6) ℂ)
    (D : X → Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (Ginf : Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (hH : ∀ᶠ x in l, (adaptedSourceGram (K x) (C x) (T x)).PosDef)
    (hinf : Ginf.PosDef)
    (hDdet : ∀ᶠ x in l, (D x).det = ((Real.sqrt (L x) : ℂ) ^ 90)⁻¹)
    (hsource : Tendsto (fun x => basisCongruence
      (adaptedSourceGram (K x) (C x) (T x)) (D x)) l (𝓝 Ginf))
    (c : ℝ) (hc : 0 < c)
    (hquotient : Tendsto (fun x => L x ^ 2 *
      (adaptedQuotientCometric (K x) (C x) (T x)).det.re) l (𝓝 c)) :
    LogExpansion l L (fun x => Real.log (determinantNorm (K x))) 0 44 ∧
      ∀ eps : ℝ, 0 < eps → ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ x in l, -eps * L x - B ≤ -Real.log (determinantNorm (K x)) := by
  have hs := source_log_expansion_of_normalized_gram L hL
    (fun x => adaptedSourceGram (K x) (C x) (T x)) D Ginf hH hinf hDdet hsource
  have hq := quotient_log_correction_limit
    (fun x => adaptedQuotientCometric (K x) (C x) (T x)) L c hc
    (hL.eventually (eventually_gt_atTop (0 : ℝ))) hquotient
  have hqe : LogExpansion l L
      (fun x => Real.log (determinantQuotientNorm (adaptedQuotientCometric (K x) (C x) (T x))))
      0 1 := by
    apply logExpansion_of_remainder_limit (r := -(1 / 2 : ℝ) * Real.log c)
    simpa only [zero_mul, sub_zero, one_mul] using hq
  have hk := one_node_kernel_log_expansion L K C T hH hs hqe
  exact ⟨hk, fun eps heps => one_node_kernel_sublinear_lower L _ hL hk eps heps⟩

/-- The target frame is unchanged when only the actual kernel frame is
changed. This is an honest source-frame matrix, rather than a scalar ledger. -/
def kernelSplitFrame (U : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ := Matrix.fromBlocks U 0 0 1

theorem kernelSplitFrame_det (U : Matrix (Fin k) (Fin k) ℂ) :
    (kernelSplitFrame (r := r) U).det = U.det := by
  simp [kernelSplitFrame]

theorem kernelSplitFrame_inclusion (U : Matrix (Fin k) (Fin k) ℂ) :
    kernelSplitFrame (r := r) U * kernelInclusion = kernelInclusion * U := by
  simp [kernelSplitFrame, kernelInclusion, Matrix.fromBlocks_mul_fromRows]

theorem targetProjection_kernelSplitFrame (U : Matrix (Fin k) (Fin k) ℂ) :
    targetProjection (k := k) (r := r) * kernelSplitFrame U = targetProjection := by
  simp [targetProjection, kernelSplitFrame, Matrix.fromCols_mul_fromBlocks]

theorem kernelSplitFrame_inv (U : Matrix (Fin k) (Fin k) ℂ) (hU : IsUnit U) :
    (kernelSplitFrame (r := r) U)⁻¹ = kernelSplitFrame U⁻¹ := by
  have h := Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff U
    (0 : Matrix (Fin k) (Fin r) ℂ) (1 : Matrix (Fin r) (Fin r) ℂ)
    ⟨fun _ => isUnit_one, fun _ => hU⟩
  simpa only [kernelSplitFrame, Matrix.mul_zero, Matrix.zero_mul, neg_zero,
    inv_one] using h

/-- The quotient cometric is unchanged by an actual source-frame change
which fixes target coordinates. The kernel frame factor cannot enter it. -/
theorem kernelSplitFrame_quotient_unchanged
    (H : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ) (U : Matrix (Fin k) (Fin k) ℂ)
    (hU : IsUnit U) :
    targetProjection * (basisCongruence H (kernelSplitFrame U))⁻¹ * targetProjection.conjTranspose =
      targetProjection * H⁻¹ * targetProjection.conjTranspose := by
  unfold basisCongruence
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv,
    kernelSplitFrame_inv U hU]
  have hp := targetProjection_kernelSplitFrame (r := r) U⁻¹
  have hps : (kernelSplitFrame (r := r) U⁻¹).conjTranspose *
      (targetProjection (k := k) (r := r)).conjTranspose = targetProjection.conjTranspose := by
    rw [← Matrix.conjTranspose_mul, hp]
  simp only [← Matrix.mul_assoc]
  rw [hp]
  rw [Matrix.mul_assoc (targetProjection * H⁻¹), hps]

/-- The actual induced kernel Gram after this source-frame change is the
same kernel-frame congruence. -/
theorem kernelSplitFrame_inducedGram
    (H : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ) (U : Matrix (Fin k) (Fin k) ℂ) :
    inducedKernelGram (basisCongruence H (kernelSplitFrame U)) =
      basisCongruence (inducedKernelGram H) U := by
  simp only [inducedKernelGram, basisCongruence]
  calc
    (kernelInclusion (k := k) (r := r)).conjTranspose *
        ((kernelSplitFrame (r := r) U).conjTranspose * H * kernelSplitFrame U) * kernelInclusion =
      (kernelSplitFrame (r := r) U * kernelInclusion (k := k) (r := r)).conjTranspose * H *
        (kernelSplitFrame (r := r) U * kernelInclusion (k := k) (r := r)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [kernelSplitFrame_inclusion]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Both actual determinant Grams carry the same frame factor. -/
theorem kernelSplitFrame_norms
    (H : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℂ) (U : Matrix (Fin k) (Fin k) ℂ) :
    determinantNorm (basisCongruence H (kernelSplitFrame U)) = ‖U.det‖ * determinantNorm H ∧
      determinantNorm (inducedKernelGram (basisCongruence H (kernelSplitFrame U))) =
        ‖U.det‖ * determinantNorm (inducedKernelGram H) := by
  constructor
  · rw [determinantNorm_congruence, kernelSplitFrame_det]
  · rw [kernelSplitFrame_inducedGram, determinantNorm_congruence]

/-- A concrete kernel-frame transition with determinant `t^24`. -/
def descentKernelFrame (t : ℂ) : Matrix (Fin 183) (Fin 183) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then t ^ 24 else 1)

theorem descentKernelFrame_det (t : ℂ) : (descentKernelFrame t).det = t ^ 24 := by
  simp [descentKernelFrame, Matrix.det_diagonal]

/-- The `t^24` factor is present in both actual source and induced-kernel
Gram norms. In particular it cannot be discarded as a positive saving. -/
theorem descent_t24_actual_norms
    (H : Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ) (t : ℂ) :
    determinantNorm (basisCongruence H (kernelSplitFrame (descentKernelFrame t))) =
      ‖t ^ 24‖ * determinantNorm H ∧
    determinantNorm (inducedKernelGram
      (basisCongruence H (kernelSplitFrame (descentKernelFrame t)))) =
      ‖t ^ 24‖ * determinantNorm (inducedKernelGram H) := by
  simpa only [descentKernelFrame_det] using kernelSplitFrame_norms H (descentKernelFrame t)

/-- The actual `t^24` source/kernel transition preserves the proved induced
kernel determinant comparison and leaves the target quotient unchanged. -/
theorem descent_t24_actual_isometry
    (K : Matrix (Fin 183) (Fin 183) ℂ) (C : Matrix (Fin 183) (Fin 6) ℂ)
    (T : Matrix (Fin 6) (Fin 6) ℂ) (hH : (adaptedSourceGram K C T).PosDef)
    (t : ℂ) (ht : t ≠ 0) :
    determinantNorm (basisCongruence (adaptedSourceGram K C T)
      (kernelSplitFrame (descentKernelFrame t))) =
        determinantNorm (inducedKernelGram (basisCongruence (adaptedSourceGram K C T)
          (kernelSplitFrame (descentKernelFrame t)))) *
            determinantQuotientNorm (adaptedQuotientCometric K C T) ∧
    targetProjection * (basisCongruence (adaptedSourceGram K C T)
      (kernelSplitFrame (descentKernelFrame t)))⁻¹ * targetProjection.conjTranspose =
        adaptedQuotientCometric K C T := by
  have hn := descent_t24_actual_norms (adaptedSourceGram K C T) t
  constructor
  · rw [hn.1, hn.2, adapted_kernel_determinant_isometry K C T hH]
    ring
  · apply kernelSplitFrame_quotient_unchanged
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [descentKernelFrame_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)

/-- A determinant-frame factor simultaneously present in source and kernel
is retained and cancels from their quotient. -/
theorem simultaneous_frame_factor_cancel (source kernel quotient d : ℝ)
    (hd : d ≠ 0) (hisometry : source = kernel * quotient) :
    (d * source) / (d * kernel) = source / kernel ∧
      d * source = (d * kernel) * quotient := by
  constructor
  · exact mul_div_mul_left source kernel hd
  · rw [hisometry]; ring

/-- The known descent transition contributes the same `t^24` determinant
factor in the source and kernel. Its quotient contribution is exactly zero. -/
theorem descent_t24_factor_cancel (t : ℂ) (ht : t ≠ 0)
    (source kernel quotient : ℝ) (hisometry : source = kernel * quotient) :
    (‖t ^ 24‖ * source) / (‖t ^ 24‖ * kernel) = source / kernel ∧
      ‖t ^ 24‖ * source = (‖t ^ 24‖ * kernel) * quotient ∧
      Real.log ‖t ^ 24‖ = 24 * Real.log ‖t‖ := by
  have h := simultaneous_frame_factor_cancel source kernel quotient ‖t ^ 24‖
    (norm_ne_zero_iff.mpr (pow_ne_zero _ ht)) hisometry
  refine ⟨h.1, h.2, ?_⟩
  rw [norm_pow, Real.log_pow]
  norm_num

end ArithCoh.Parshin.PrymOneNodeRealization
