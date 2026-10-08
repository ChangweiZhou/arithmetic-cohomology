import RequestProject.Parshin.PrymBoundaryAnalytic.WeightedProfiles
import RequestProject.Parshin.PrymBoundaryAnalytic.ResidueGram
import RequestProject.Parshin.PrymOneNodeMetric.TensorMetric
import RequestProject.Parshin.PrymOneNodeRealization.GlobalProducts
import RequestProject.Parshin.PrymOneNodeRealization.SelectedProducts
import RequestProject.Parshin.PrymOneNodeRealization.ColumnSelection
import RequestProject.Parshin.PrymOneNodeRealization.KernelMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Entrywise plumbing and residue data produce the whole normalized
multiplication limit. No final matrix, quotient-norm, or kernel estimate is
an input. Geometric identification of the stable holomorphic frames and their
Hodge metrics with these plumbing data remains a named foundation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymOneNodeRealization

open PrymOneNodeMetric PrymBoundaryAnalytic PrymGramMetricAdapter PrymArakelovSeparating PrymSeparating

/-- Exponential decay dominates every fixed logarithmic power. -/
theorem log_power_scalar_decay (a : ℝ) :
    Tendsto (fun z : ℂ => ((|Real.log ‖z‖| ^ a : ℝ) : ℂ) * z)
      (𝓝[≠] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero
    (s := -1) a (by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_neg_one, div_inv_eq_mul] at h
  have hn := h.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  convert hn using 1
  funext z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rfl

/-- The factor of z follows from differentiability and actual vanishing,
using the divided slope; an O(z) or final scaled limit is not assumed. -/
theorem logarithmic_vanishing (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0)
    (hf0 : f 0 = 0) (a : ℝ) :
    Tendsto (fun z => ((|Real.log ‖z‖| ^ a : ℝ) : ℂ) * f z)
      (𝓝[≠] 0) (𝓝 0) := by
  have hd : Tendsto (dslope f 0) (𝓝[≠] 0) (𝓝 (dslope f 0 0)) :=
    (continuousAt_dslope_same.mpr hf).tendsto.mono_left nhdsWithin_le_nhds
  have hs (z : ℂ) : z * dslope f 0 z = f z := by
    simpa only [sub_zero, smul_eq_mul, hf0] using sub_smul_dslope f 0 z
  have h := (log_power_scalar_decay a).mul hd
  simp only [zero_mul] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun z => by
    dsimp only
    rw [mul_assoc, hs z])

/-- On a root-label cover t=z^m, this is sqrt(-log|t|) near the puncture.
The absolute value makes the definition total away from that local domain. -/
def neckScale (m : ℝ) (z : ℂ) : ℝ := Real.sqrt (m * |Real.log ‖z‖|)

theorem neckScale_sq (m : ℝ) (hm : 0 < m) (z : ℂ) :
    neckScale m z ^ 2 = m * |Real.log ‖z‖| :=
  Real.sq_sqrt (mul_nonneg hm.le (abs_nonneg _))

theorem neckScale_tendsto (m : ℝ) (hm : 0 < m) :
    Tendsto (neckScale m) (𝓝[≠] (0 : ℂ)) atTop := by
  have hl := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  exact Real.tendsto_sqrt_atTop.comp
    ((tendsto_abs_atBot_atTop.comp hl).const_mul_atTop hm)

theorem neckScale_pos (m : ℝ) (hm : 0 < m) (z : ℂ)
    (hz : z ≠ 0) (hsmall : ‖z‖ < 1) : 0 < neckScale m z := by
  apply Real.sqrt_pos.mpr
  apply mul_pos hm
  exact abs_pos.mpr (ne_of_lt (Real.log_neg (norm_pos_iff.mpr hz) hsmall))

theorem neckScale_vanishing (m : ℝ) (hm : 0 < m)
    (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (hf0 : f 0 = 0) :
    Tendsto (fun z => (neckScale m z : ℂ) * f z) (𝓝[≠] 0) (𝓝 0) := by
  have h := (logarithmic_vanishing f hf hf0 (1 / 2)).const_mul
    ((Real.sqrt m : ℝ) : ℂ)
  simp only [mul_zero] at h
  convert h using 1
  funext z
  simp only [neckScale, Real.sqrt_mul hm.le, Real.sqrt_eq_rpow, Complex.ofReal_mul]
  ring

theorem neckScale_sq_vanishing (m : ℝ) (hm : 0 < m)
    (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (hf0 : f 0 = 0) :
    Tendsto (fun z => ((neckScale m z : ℂ) ^ 2) * f z) (𝓝[≠] 0) (𝓝 0) := by
  have h := (logarithmic_vanishing f hf hf0 1).const_mul (m : ℂ)
  simp only [mul_zero] at h
  convert h using 1
  funext z
  rw [← Complex.ofReal_pow, neckScale_sq m hm, Complex.ofReal_mul, Real.rpow_one]
  ring

/-- A product's double-pole coefficient is the product of its residues.
In particular both bounded and mixed columns vanish when a factor is regular. -/
theorem double_coefficient_zero (coefficient factor left right : ℂ)
    (hproduct : coefficient = factor * (left * right))
    (hregular : left = 0 ∨ right = 0) : coefficient = 0 := by
  rcases hregular with hl | hr
  · simp [hproduct, hl]
  · simp [hproduct, hr]

def columnNormalizer {n : ℕ} (r : ℝ) (weight : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun j => ((r : ℂ)⁻¹) ^ weight j)

theorem columnNormalizer_eq_targetScale {n : ℕ} (r : ℝ) (weight : Fin n → ℕ) :
    columnNormalizer r weight = targetScale (fun j => r⁻¹ ^ weight j) := by
  simp only [columnNormalizer, targetScale, Complex.ofReal_pow, Complex.ofReal_inv]

theorem columnNormalizer_isUnit {n : ℕ} (r : ℝ) (hr : 0 < r)
    (weight : Fin n → ℕ) : IsUnit (columnNormalizer r weight) := by
  rw [columnNormalizer_eq_targetScale]
  exact targetScale_isUnit _ (fun _ => pow_pos (inv_pos.mpr hr) _)

theorem columnNormalizer_star {n : ℕ} (r : ℝ) (weight : Fin n → ℕ) :
    (columnNormalizer r weight).conjTranspose = columnNormalizer r weight := by
  rw [columnNormalizer_eq_targetScale, targetScale_conjTranspose]

theorem fullDelta0Weights_entry (r : ℝ) (i : Fin 6) :
    fullDelta0Weights r i = if i = 5 then r ^ 2 else 1 := by
  fin_cases i <;> simp [fullDelta0Weights]

def stableLimitMatrix {n : ℕ} (weight : Fin n → ℕ)
    (A₀ : Matrix (Fin 6) (Fin n) ℂ) : Matrix (Fin 6) (Fin n) ℂ :=
  fun i j => if i = 5 then (if weight j = 2 then A₀ i j else 0)
    else (if weight j = 0 then A₀ i j else 0)

theorem normalizedMultiplication_entry {n : ℕ} (r : ℝ)
    (weight : Fin n → ℕ) (A : Matrix (Fin 6) (Fin n) ℂ) (i : Fin 6) (j : Fin n) :
    (targetScale (fullDelta0Weights r) * A * columnNormalizer r weight) i j =
      (if i = 5 then (r : ℂ) ^ 2 else 1) * A i j * ((r : ℂ)⁻¹) ^ weight j := by
  by_cases hi : i = 5 <;>
    simp [targetScale, columnNormalizer, Matrix.diagonal_mul, Matrix.mul_diagonal,
      fullDelta0Weights_entry, hi]

/-- The whole matrix limit is derived from holomorphy and the actual
double-residue vanishing of bounded and mixed products. -/
theorem normalized_multiplication_limit {X : Type*} {l : Filter X} {n : ℕ}
    (z : X → ℂ) (hz : Tendsto z l (𝓝[≠] 0)) (m : ℝ) (hm : 0 < m)
    (weight : Fin n → ℕ) (hw : ∀ j, weight j ≤ 2)
    (A : ℂ → Matrix (Fin 6) (Fin n) ℂ)
    (holomorphic : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) 0)
    (no_double : ∀ j, weight j < 2 → A 0 5 j = 0)
    (hscale : ∀ x, 0 < neckScale m (z x)) :
    Tendsto (fun x => targetScale (fullDelta0Weights (neckScale m (z x))) *
      A (z x) * columnNormalizer (neckScale m (z x)) weight) l
      (𝓝 (stableLimitMatrix weight (A 0))) := by
  have hr := (neckScale_tendsto m hm).comp hz
  have hinv : Tendsto (fun x => ((neckScale m (z x) : ℝ)⁻¹ : ℂ)) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hr).ofReal
  have he (i : Fin 6) (j : Fin n) :
      Tendsto (fun x => A (z x) i j) l (𝓝 (A 0 i j)) :=
    (holomorphic i j).continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hi : i = 5
  · subst i
    by_cases h0 : weight j = 0
    · simpa only [normalizedMultiplication_entry, stableLimitMatrix, if_pos rfl,
        h0, pow_zero, mul_one, show (0 : ℕ) ≠ 2 by decide, if_false]
        using (neckScale_sq_vanishing m hm (fun w => A w 5 j)
          (holomorphic 5 j) (no_double j (by omega))).comp hz
    · by_cases h1 : weight j = 1
      · have hv := (neckScale_vanishing m hm (fun w => A w 5 j)
          (holomorphic 5 j) (no_double j (by omega))).comp hz
        simp only [stableLimitMatrix, if_pos rfl, h1,
          show (1 : ℕ) ≠ 2 by decide, if_false]
        apply hv.congr'
        refine Filter.Eventually.of_forall (fun x => ?_)
        dsimp only [Function.comp_apply]
        simp only [normalizedMultiplication_entry, stableLimitMatrix, if_pos rfl,
          h1, pow_one, show (1 : ℕ) ≠ 2 by decide, if_false]
        have hrC : (neckScale m (z x) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hscale x))
        field_simp [hrC]
        simp only [ite_true]
        <;> ring
      · have h2 : weight j = 2 := by have := hw j; omega
        simp only [stableLimitMatrix, if_pos rfl, h2, if_pos rfl]
        apply (he 5 j).congr'
        refine Filter.Eventually.of_forall (fun x => ?_)
        dsimp only
        simp only [normalizedMultiplication_entry, stableLimitMatrix, if_pos rfl, h2]
        have hrC : (neckScale m (z x) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hscale x))
        field_simp [hrC]
        simp only [ite_true]
        <;> ring
  · by_cases h0 : weight j = 0
    · simpa only [normalizedMultiplication_entry, stableLimitMatrix, hi, if_false,
        h0, if_pos rfl, pow_zero, one_mul, mul_one] using he i j
    · by_cases h1 : weight j = 1
      · simpa only [normalizedMultiplication_entry, stableLimitMatrix, hi, if_false,
          h0, h1, show (1 : ℕ) ≠ 0 by decide, pow_one, one_mul, mul_zero]
          using (he i j).mul hinv
      · have h2 : weight j = 2 := by have := hw j; omega
        simpa only [normalizedMultiplication_entry, stableLimitMatrix, hi, if_false,
          h0, h2, show (2 : ℕ) ≠ 0 by decide, one_mul, zero_pow (by decide : 2 ≠ 0),
          mul_zero] using (he i j).mul (hinv.pow 2)

/-- The geometric six-product minor survives normalization: only the last
column loses its bounded coefficients, and its nonzero residue coefficient stays. -/
theorem stableLimit_selected_matrix {n : ℕ} (weight : Fin n → ℕ)
    (A₀ : Matrix (Fin 6) (Fin n) ℂ) (s : Fin 6 → Fin n)
    (hsweight : ∀ j, weight (s j) = if j = 5 then 2 else 0)
    (u v c h j : ℂ) (a b d : Fin 3 → ℂ)
    (hproducts : A₀.submatrix id s = geometricProductMatrix u v c h j a b d) :
    (stableLimitMatrix weight A₀).submatrix id s =
      geometricProductMatrix u v c 0 0 a b 0 := by
  have he (i k : Fin 6) : A₀ i (s k) = geometricProductMatrix u v c h j a b d i k :=
    congrFun (congrFun hproducts i) k
  ext i k
  simp only [Matrix.submatrix_apply, id_eq, stableLimitMatrix, he i k, hsweight k]
  fin_cases i <;> fin_cases k <;> simp [geometricProductMatrix]

theorem stableLimit_selected_isUnit {n : ℕ} (weight : Fin n → ℕ)
    (A₀ : Matrix (Fin 6) (Fin n) ℂ) (s : Fin 6 → Fin n)
    (hsweight : ∀ j, weight (s j) = if j = 5 then 2 else 0)
    (u v c h j : ℂ) (a b d : Fin 3 → ℂ)
    (hproducts : A₀.submatrix id s = geometricProductMatrix u v c h j a b d)
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) :
    IsUnit ((stableLimitMatrix weight A₀).submatrix id s) := by
  rw [stableLimit_selected_matrix weight A₀ s hsweight u v c h j a b d hproducts]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [geometricProductMatrix_det]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu hv) hc)


/-- The quotient symmetric-square metric is positive because it is the
restriction of the actual tensor-product metric along an injective map. -/
theorem symmetricSquareGram_posDef (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.PosDef) : (symmetricSquareGram H).PosDef := by
  rw [symmetricSquareGram_tensor_restriction]
  exact (hH.kronecker hH).conjTranspose_mul_mul_same
    symmetricTensorInclusion_injective

/-- Positivity of a direct sum is derived from the square factorizations of
its individual positive blocks; it is not a packet positivity assumption. -/
theorem blockDiagonal_posDef {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] [DecidableEq n]
    (M : ι → Matrix n n ℂ) (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal M).PosDef := by
  have hex : ∀ i, ∃ B : Matrix n n ℂ, IsUnit B ∧ M i = B.conjTranspose * B := by
    intro i
    simpa only [Matrix.star_eq_conjTranspose] using
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp (hM i).isStrictlyPositive
  choose B hB hfactor using hex
  have hunit : IsUnit (Matrix.blockDiagonal B) :=
    (Pi.isUnit_iff.mpr hB).map (Matrix.blockDiagonalRingHom n ι ℂ)
  have hfactor' : M = fun i => (B i).conjTranspose * B i := funext hfactor
  rw [hfactor', Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit)

/-- Reindexing along a genuine equivalence preserves positivity. -/
theorem reindex_posDef {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (e : n ≃ m) (M : Matrix n n ℂ)
    (hM : M.PosDef) : (Matrix.reindex e e M).PosDef := by
  apply (hM.posSemidef.submatrix e.symm).posDef_iff_isUnit.mpr
  exact hM.isUnit.map (Matrix.reindexAlgEquiv ℂ ℂ e).toRingHom

/-- `blockDiagonal` puts the root index second; the stated column convention
puts it first and then uses the actual finite-product equivalence. -/
def sourceHodgeColumnEquiv : (Fin 3 × Fin 63) ≃ Fin 189 :=
  (Equiv.prodComm (Fin 3) (Fin 63)).trans finProdFinEquiv

def sourceHodgeReindex (M : Fin 63 → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 189) (Fin 189) ℂ :=
  Matrix.reindex sourceHodgeColumnEquiv sourceHodgeColumnEquiv (Matrix.blockDiagonal M)

theorem sourceHodgeReindex_mul (M N : Fin 63 → Matrix (Fin 3) (Fin 3) ℂ) :
    sourceHodgeReindex (fun i => M i * N i) = sourceHodgeReindex M * sourceHodgeReindex N := by
  simpa only [sourceHodgeReindex, Matrix.blockDiagonal_mul,
    ← Matrix.reindexAlgEquiv_apply ℂ ℂ] using
    (Matrix.reindexAlgEquiv ℂ ℂ sourceHodgeColumnEquiv).map_mul
      (Matrix.blockDiagonal M) (Matrix.blockDiagonal N)

theorem sourceHodgeReindex_tendsto {X : Type*} {l : Filter X}
    (M : X → Fin 63 → Matrix (Fin 3) (Fin 3) ℂ)
    (M₀ : Fin 63 → Matrix (Fin 3) (Fin 3) ℂ)
    (hM : ∀ i, Tendsto (fun x => M x i) l (𝓝 (M₀ i))) :
    Tendsto (fun x => sourceHodgeReindex (M x)) l (𝓝 (sourceHodgeReindex M₀)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let a := sourceHodgeColumnEquiv.symm i
  let b := sourceHodgeColumnEquiv.symm j
  change Tendsto (fun x => if a.2 = b.2 then M x a.2 a.1 b.1 else 0) l
    (𝓝 (if a.2 = b.2 then M₀ a.2 a.1 b.1 else 0))
  split_ifs
  · exact ((hM a.2).apply_nhds a.1).apply_nhds b.1
  · exact tendsto_const_nhds

def sourceHodgeGram (H : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 189) (Fin 189) ℂ :=
  sourceHodgeReindex (fun i => symmetricSquareGram (H i))

theorem sourceHodgeGram_posDef (H : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ)
    (hH : ∀ i, (H i).PosDef) : (sourceHodgeGram H).PosDef := by
  apply reindex_posDef
  exact blockDiagonal_posDef _ (fun i => symmetricSquareGram_posDef (H i) (hH i))

def sourceHodgeNormalizerBlock (toric : Fin 63 → Bool) (r : ℝ) (i : Fin 63) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if toric i then squareScale r⁻¹ else 1

def sourceHodgeNormalizer (toric : Fin 63 → Bool) (r : ℝ) :
    Matrix (Fin 189) (Fin 189) ℂ :=
  sourceHodgeReindex (sourceHodgeNormalizerBlock toric r)

def sourceHodgeLimitBlock (toric : Fin 63 → Bool) (κ h : Fin 63 → ℝ)
    (H₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 63) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if toric i then Matrix.diagonal
    ![((κ i ^ 2 : ℝ) : ℂ),((κ i * h i / 2 : ℝ) : ℂ),((h i ^ 2 : ℝ) : ℂ)]
  else symmetricSquareGram (H₀ i)

def sourceHodgeLimitGram (toric : Fin 63 → Bool) (κ h : Fin 63 → ℝ)
    (H₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 189) (Fin 189) ℂ :=
  sourceHodgeReindex (sourceHodgeLimitBlock toric κ h H₀)

/-- The normalized source limit is produced from ordinary residue/remainder
data and compact Hodge Gram limits for the bounded roots. The source is the
orthogonal direct sum of the actual symmetric-square Gram blocks. -/
theorem sourceHodgeGram_normalized_limit {X : Type*} {l : Filter X}
    (toric : Fin 63 → Bool) (r : X → ℝ) (κ h : Fin 63 → ℝ)
    (H : X → Fin 63 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : X → Fin 63 → Matrix (Fin 2) (Fin 2) ℂ)
    (B₀ H₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ)
    (hr : Tendsto r l atTop)
    (hordinary : ∀ x i, toric i = true → H x i = residueGram (r x) (κ i) (B x i))
    (hB : ∀ i, toric i = true → Tendsto (fun x => B x i) l (𝓝 (B₀ i)))
    (hregular : ∀ i, toric i = true → B₀ i 1 1 = (h i : ℂ))
    (hbounded : ∀ i, toric i = false → Tendsto (fun x => H x i) l (𝓝 (H₀ i))) :
    Tendsto (fun x => sourceHodgeNormalizer toric (r x) * sourceHodgeGram (H x) *
      sourceHodgeNormalizer toric (r x)) l (𝓝 (sourceHodgeLimitGram toric κ h H₀)) := by
  have hblock : ∀ i, Tendsto (fun x =>
      sourceHodgeNormalizerBlock toric (r x) i * symmetricSquareGram (H x i) *
        sourceHodgeNormalizerBlock toric (r x) i) l
      (𝓝 (sourceHodgeLimitBlock toric κ h H₀ i)) := by
    intro i
    cases hi : toric i with
    | false =>
      simpa only [sourceHodgeNormalizerBlock, sourceHodgeLimitBlock, hi,
        Bool.false_eq_true, if_false, Matrix.one_mul, Matrix.mul_one] using
        symmetricSquareGram_continuous.continuousAt.tendsto.comp (hbounded i hi)
    | true =>
      simpa only [sourceHodgeNormalizerBlock, sourceHodgeLimitBlock, hi, if_true,
        hordinary _ i hi] using
        residue_square_gram_limit r (κ i) (h i) (fun x => B x i) (B₀ i)
          hr (hB i hi) (hregular i hi)
  convert sourceHodgeReindex_tendsto _ _ hblock using 1
  funext x
  simp only [sourceHodgeNormalizer, sourceHodgeGram, sourceHodgeReindex_mul]

/-- Strict positivity is derived blockwise, including arbitrary positive
bounded limiting Hodge matrices; no full source positivity is supplied. -/
theorem sourceHodgeLimitGram_posDef (toric : Fin 63 → Bool) (κ h : Fin 63 → ℝ)
    (H₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ)
    (hκ : ∀ i, toric i = true → 0 < κ i)
    (hh : ∀ i, toric i = true → 0 < h i)
    (hbounded : ∀ i, toric i = false → (H₀ i).PosDef) :
    (sourceHodgeLimitGram toric κ h H₀).PosDef := by
  apply reindex_posDef
  apply blockDiagonal_posDef
  intro i
  cases hi : toric i with
  | false =>
    simpa only [sourceHodgeLimitBlock, hi, Bool.false_eq_true, if_false] using
      symmetricSquareGram_posDef (H₀ i) (hbounded i hi)
  | true =>
    simpa only [sourceHodgeLimitBlock, hi, if_true] using
      square_limit_posDef (κ i) (h i) (hκ i hi) (hh i hi)

/-- Squared metric exponents in the toric-first block convention. -/
def sourceHodgeWeight (toric : Fin 63 → Bool) (j : Fin 189) : ℕ :=
  let p := (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).symm j
  if toric p.1 then ![2,1,0] p.2 else 0

/-- Each of the thirty toric blocks contributes `2+1+0=3`. -/
theorem sourceHodgeWeight_sum (toric : Fin 63 → Bool)
    (hcount : (Finset.univ.filter (fun i => toric i = true)).card = 30) :
    ∑ j, sourceHodgeWeight toric j = 90 := by
  classical
  rw [← (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).sum_comp]
  simp only [sourceHodgeWeight, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ i : Fin 63, (∑ j : Fin 3, if toric i then ![2,1,0] j else 0) =
      if toric i then 3 else 0 := by
    intro i
    cases hi : toric i <;> simp [Fin.sum_univ_succ]
  simp_rw [hsum]
  rw [← Finset.sum_filter]
  simp [hcount]

/-- The block normalizer is exactly the generic coordinate normalizer,
expressed using the derived squared Hodge weights. -/
theorem sourceHodgeNormalizer_eq_diagonal (toric : Fin 63 → Bool) (r : ℝ) :
    sourceHodgeNormalizer toric r =
      Matrix.diagonal (fun j => ((r : ℂ)⁻¹) ^ sourceHodgeWeight toric j) := by
  have hblock : sourceHodgeNormalizerBlock toric r = fun i => Matrix.diagonal
      (fun j : Fin 3 => ((r : ℂ)⁻¹) ^ (if toric i then ![2,1,0] j else 0)) := by
    funext i
    ext j k
    cases hi : toric i
    · simp [sourceHodgeNormalizerBlock, hi, Matrix.diagonal_apply, Matrix.one_apply]
    · fin_cases j <;> fin_cases k <;>
        simp [sourceHodgeNormalizerBlock, hi, squareScale,
          Complex.ofReal_inv]
  rw [sourceHodgeNormalizer, hblock, sourceHodgeReindex, Matrix.blockDiagonal_diagonal]
  rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

/-- The determinant exponent follows from the thirty ordinary blocks,
rather than being supplied as a source determinant hypothesis. -/
theorem sourceHodgeNormalizer_det (toric : Fin 63 → Bool) (r : ℝ)
    (hcount : (Finset.univ.filter (fun i => toric i = true)).card = 30) :
    (sourceHodgeNormalizer toric r).det = ((r : ℂ) ^ 90)⁻¹ := by
  rw [sourceHodgeNormalizer_eq_diagonal, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, sourceHodgeWeight_sum toric hcount, inv_pow]



/-- Actual source-frame covariance of the quotient cometric, for arbitrary
finite source and target coordinate types. No Gram positivity is needed for
this matrix identity. -/
theorem quotientCometric_source_frame
    {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (A : Matrix τ ι ℂ) (G U : Matrix ι ι ℂ) (hU : IsUnit U) :
    (A * U) * (basisCongruence G U)⁻¹ * (A * U).conjTranspose =
      A * G⁻¹ * A.conjTranspose := by
  have hu := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hustar : U⁻¹.conjTranspose * U.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hu, Matrix.conjTranspose_one]
  unfold basisCongruence
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul]
  calc
    (A * U) * (U⁻¹ * (G⁻¹ * U⁻¹.conjTranspose)) *
        (U.conjTranspose * A.conjTranspose) =
      A * (U * U⁻¹) * G⁻¹ * (U⁻¹.conjTranspose * U.conjTranspose) * A.conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, hustar]; simp

/-- Source reindexing changes neither the actual map nor its quotient
cometric. In particular `ι=Fin 189` and `κ=Fin 183 ⊕ Fin 6` are allowed. -/
theorem quotientCometric_source_reindex
    {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]
    (A : Matrix τ ι ℂ) (G : Matrix ι ι ℂ) (e : ι ≃ κ) :
    (A.submatrix id e.symm) * (Matrix.reindex e e G)⁻¹ *
        (A.submatrix id e.symm).conjTranspose = A * G⁻¹ * A.conjTranspose := by
  have hstar : (A.submatrix id e.symm).conjTranspose =
      A.conjTranspose.submatrix e.symm id := by
    ext i j
    rfl
  rw [Matrix.inv_reindex, Matrix.reindex_apply, hstar,
    Matrix.submatrix_mul_equiv A G⁻¹ id e.symm e.symm,
    Matrix.submatrix_mul_equiv (A * G⁻¹) A.conjTranspose id e.symm id]
  rfl

/-- Fin-indexed adapter for the frozen quotient-cometric definition. -/
theorem quotientCometric_source_frame_fin {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℂ) (G U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnit U) :
    quotientCometric (A * U) (basisCongruence G U) = quotientCometric A G :=
  quotientCometric_source_frame A G U hU


theorem sourceHodgeWeight_eq_geometricColumnWeight (toric : Fin 63 → Bool) :
    sourceHodgeWeight toric = geometricColumnWeight toric := rfl

/-- Toric-first residue coordinates of the two actual factor forms.
Bounded roots have zero residues in both directions. -/
def sourceHodgeResidue (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ)
    (root : Fin 63) : Fin 2 → ℂ :=
  if toric root then ![rho root,0] else 0

/-- The last target coefficient is the primitive product of the two
residues, with the root's cover/base-change coefficient retained. -/
def sourceDoubleCoefficient (factor : Fin 63 → ℂ) (toric : Fin 63 → Bool)
    (rho : Fin 63 → ℂ) (j : Fin 189) : ℂ :=
  let p := (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).symm j
  let residue := sourceHodgeResidue toric rho p.1
  factor p.1 * ![residue 0 ^ 2,residue 0 * residue 1,residue 1 ^ 2] p.2

theorem sourceHodgeWeight_le_two (toric : Fin 63 → Bool) (j : Fin 189) :
    sourceHodgeWeight toric j ≤ 2 := by
  obtain ⟨⟨root, monomial⟩, rfl⟩ :=
    (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).surjective j
  cases ht : toric root <;> fin_cases monomial <;>
    simp [sourceHodgeWeight, ht]

/-- Computing the primitive residue products automatically removes every
bounded and mixed column; only a toric residue square can survive. -/
theorem sourceDoubleCoefficient_eq_weight_two (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ) (j : Fin 189) :
    sourceDoubleCoefficient factor toric rho j =
      if sourceHodgeWeight toric j = 2 then
        factor ((finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).symm j).1 *
          rho ((finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).symm j).1 ^ 2
      else 0 := by
  obtain ⟨⟨root, monomial⟩, rfl⟩ :=
    (finProdFinEquiv : (Fin 63 × Fin 3) ≃ Fin 189).surjective j
  cases ht : toric root <;> fin_cases monomial <;>
    simp [sourceDoubleCoefficient, sourceHodgeWeight, sourceHodgeResidue, ht]

theorem sourceDoubleCoefficient_zero_of_weight_lt_two (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ) (j : Fin 189)
    (hw : sourceHodgeWeight toric j < 2) :
    sourceDoubleCoefficient factor toric rho j = 0 := by
  rw [sourceDoubleCoefficient_eq_weight_two, if_neg (Nat.ne_of_lt hw)]

/-- A primitive double-residue identity for the actual stable
multiplication matrix supplies its required last-row vanishing. -/
theorem last_coefficient_zero_of_sourceDoubleCoefficient
    (A₀ : Matrix (Fin 6) (Fin 189) ℂ) (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ)
    (hresidue : ∀ j, A₀ 5 j = sourceDoubleCoefficient factor toric rho j)
    (j : Fin 189) (hw : sourceHodgeWeight toric j < 2) : A₀ 5 j = 0 := by
  rw [hresidue j]
  exact sourceDoubleCoefficient_zero_of_weight_lt_two factor toric rho j hw

theorem sourceDoubleCoefficient_ordinary_square (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ) (O : Fin 63)
    (hO : toric O = true) :
    sourceDoubleCoefficient factor toric rho (rootColumn O 0) = factor O * rho O ^ 2 := by
  simp [sourceDoubleCoefficient, sourceHodgeResidue, rootColumn, hO]

theorem sourceDoubleCoefficient_ordinary_square_ne_zero (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ) (O : Fin 63)
    (hO : toric O = true) (hfactor : factor O ≠ 0) (hrho : rho O ≠ 0) :
    sourceDoubleCoefficient factor toric rho (rootColumn O 0) ≠ 0 := by
  rw [sourceDoubleCoefficient_ordinary_square factor toric rho O hO]
  exact mul_ne_zero hfactor (pow_ne_zero 2 hrho)

theorem last_coefficient_ordinary_square_ne_zero
    (A₀ : Matrix (Fin 6) (Fin 189) ℂ) (factor : Fin 63 → ℂ)
    (toric : Fin 63 → Bool) (rho : Fin 63 → ℂ)
    (hresidue : ∀ j, A₀ 5 j = sourceDoubleCoefficient factor toric rho j)
    (O : Fin 63) (hO : toric O = true) (hfactor : factor O ≠ 0)
    (hrho : rho O ≠ 0) : A₀ 5 (rootColumn O 0) ≠ 0 := by
  rw [hresidue]
  exact sourceDoubleCoefficient_ordinary_square_ne_zero factor toric rho O hO hfactor hrho

theorem geometricColumnSelection_sourceHodge_weights (toric : Fin 63 → Bool)
    (W R O : Fin 63) (hW : toric W = false)
    (hR : toric R = false) (hO : toric O = true) :
    (fun i => sourceHodgeWeight toric (geometricColumnSelection W R O i)) =
      ![0,0,0,0,0,2] := by
  rw [sourceHodgeWeight_eq_geometricColumnWeight]
  exact geometricColumnSelection_weights toric W R O hW hR hO


/-- The collar length on the actual punctured root-label cover. -/
def neckLength (m : ℝ) (z : ℂ) : ℝ := m * |Real.log ‖z‖|

/-- The analytic length is exactly the collar length for the actual
natural root-label cover t=z^m. It is not a finite-place nodal mass. -/
theorem neckLength_root_cover (m : ℕ) (z : ℂ) (hsmall : ‖z‖ < 1) :
    neckLength (m : ℝ) z = -Real.log ‖z ^ m‖ := by
  rw [neckLength,abs_of_nonpos (Real.log_nonpos (norm_nonneg z) hsmall.le),
    norm_pow,Real.log_pow]
  ring

theorem neckLength_tendsto {X : Type*} {l : Filter X} (z : X → ℂ)
    (hz : Tendsto z l (𝓝[≠] 0)) (m : ℝ) (hm : 0 < m) :
    Tendsto (fun x => neckLength m (z x)) l atTop := by
  have hl := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  exact ((tendsto_abs_atBot_atTop.comp hl).const_mul_atTop hm).comp hz


/-- Primitive global RR, Serre-duality, residue and product identities
construct the selected sections. The actual stable coordinate dictionary
then inserts their products in the full source. No triangular selected
matrix or selected minor is an input. -/
theorem global_stable_product_frame
    {k V O F E : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup O] [Module k O]
    [AddCommGroup F] [Module k F] [AddCommGroup E] [Module k E]
    (coords : F ≃ₗ[k] (Fin 6 → k)) (mu : E →ₗ[k] F)
    (ev : V →ₗ[k] (Fin 2 → k)) [FiniteDimensional k V]
    (negative dual rootH0 : ℕ)
    (rr_three : Module.finrank k V = 2 + negative)
    (negative_vanishing : negative = 0)
    (kernel_exactness : Module.finrank k (LinearMap.ker ev) = dual)
    (rr_one : dual = rootH0) (good_root : rootH0 = 0)
    (residue : O →ₗ[k] (Fin 2 → k)) (h1 h0dual : ℕ)
    (serre : h1 = h0dual) (nontrivial : h0dual = 0)
    (exactness : h1 = 0 → Function.Surjective residue)
    (glue c : k)
    (regular : Fin 3 → E) (ramColumn : V → E) (ordinaryColumn : O → E)
    (canonical_products : ∀ i j, coords (mu (regular i)) j = if j.val = i.val then 1 else 0)
    (ram_p : ∀ s, coords (mu (ramColumn s)) 3 = (ev s 0)^2/4)
    (ram_q : ∀ s, coords (mu (ramColumn s)) 4 = (ev s 1)^2/4)
    (ram_no_double : ∀ s, coords (mu (ramColumn s)) 5 = 0)
    (ordinary_double : ∀ s, coords (mu (ordinaryColumn s)) 5 = c*(residue s 0)^2)
    (W R Ordinary : Fin 63)
    (columns : V → V → O → Fin 189 → E)
    (A₀ : V → V → O → Matrix (Fin 6) (Fin 189) k)
    (hA₀ : ∀ a b beta, A₀ a b beta =
      Matrix.of (fun i j => coords (mu (columns a b beta j)) i))
    (hregular : ∀ a b beta i, columns a b beta (rootColumn W i) = regular i)
    (hacol : ∀ a b beta, columns a b beta (rootColumn R 0) = ramColumn a)
    (hbcol : ∀ a b beta, columns a b beta (rootColumn R 2) = ramColumn b)
    (hbetacol : ∀ a b beta, columns a b beta (rootColumn Ordinary 0) = ordinaryColumn beta) :
    ∃ a b : V, ∃ beta : O,
      ev a = ![1,0] ∧ ev b = ![0,1] ∧ residue beta = ![1,glue] ∧
      (A₀ a b beta).submatrix id (geometricColumnSelection W R Ordinary) =
        geometricProductMatrix (1/4) (1/4) c
          (coords (mu (ordinaryColumn beta)) 3) (coords (mu (ordinaryColumn beta)) 4)
          (fun i => coords (mu (ramColumn a)) ⟨i.val, by omega⟩)
          (fun i => coords (mu (ramColumn b)) ⟨i.val, by omega⟩)
          (fun i => coords (mu (ordinaryColumn beta)) ⟨i.val, by omega⟩) := by
  obtain ⟨a, b, beta, ha, hb, hbeta, hproducts⟩ :=
    selected_global_product_coordinates coords mu ev negative dual rootH0
      rr_three negative_vanishing kernel_exactness rr_one good_root residue h1 h0dual
      serre nontrivial exactness glue c regular ramColumn ordinaryColumn
      canonical_products ram_p ram_q ram_no_double ordinary_double
  refine ⟨a, b, beta, ha, hb, hbeta, ?_⟩
  rw [hA₀ a b beta]
  exact (full_source_selected_products mu coords (columns a b beta) W R Ordinary
    regular ramColumn ordinaryColumn a b beta (hregular a b beta)
    (hacol a b beta) (hbcol a b beta) (hbetacol a b beta)).trans hproducts


/-- Primitive stable-frame and per-root plumbing data. The selected products
are supplied through `global_stable_product_frame`, which constructs them
from RR/Serre and the actual cover/coordinate dictionary. The `products` field
records the conclusion of that proved bridge; it is not a new geometric
foundation or an assertion that a concrete scheme family has been instantiated. No rank,
whole-matrix limit, quotient asymptotic or kernel estimate is a field here. -/
structure OneNodePlumbingData (X : Type*) (l : Filter X) where
  z : X → ℂ
  hz : Tendsto z l (𝓝[≠] 0)
  m : ℝ
  hm : 0 < m
  neck : ∀ x, z x ≠ 0 ∧ ‖z x‖ < 1
  toric : Fin 63 → Bool
  count : (Finset.univ.filter (fun i => toric i = true)).card = 30
  κ : Fin 63 → ℝ
  h : Fin 63 → ℝ
  H : X → Fin 63 → Matrix (Fin 2) (Fin 2) ℂ
  B : X → Fin 63 → Matrix (Fin 2) (Fin 2) ℂ
  B₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ
  H₀ : Fin 63 → Matrix (Fin 2) (Fin 2) ℂ
  ordinary : ∀ x i, toric i = true → H x i = residueGram (neckScale m (z x)) (κ i) (B x i)
  remainder : ∀ i, toric i = true → Tendsto (fun x => B x i) l (𝓝 (B₀ i))
  regular : ∀ i, toric i = true → B₀ i 1 1 = (h i : ℂ)
  bounded : ∀ i, toric i = false → Tendsto (fun x => H x i) l (𝓝 (H₀ i))
  κpos : ∀ i, toric i = true → 0 < κ i
  hpos : ∀ i, toric i = true → 0 < h i
  boundedPos : ∀ i, toric i = false → (H₀ i).PosDef
  metricPos : ∀ x i, (H x i).PosDef
  A : ℂ → Matrix (Fin 6) (Fin 189) ℂ
  holomorphic : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) 0
  factor : Fin 63 → ℂ
  rho : Fin 63 → ℂ
  doubleProduct : ∀ j, A 0 5 j = sourceDoubleCoefficient factor toric rho j
  W : Fin 63
  R : Fin 63
  O : Fin 63
  Wtag : toric W = false
  Rtag : toric R = false
  Otag : toric O = true
  distinct : W ≠ R
  factorNonzero : factor O ≠ 0
  residueNonzero : rho O ≠ 0
  simpleP : ℂ
  simpleQ : ℂ
  topP : Fin 3 → ℂ
  topQ : Fin 3 → ℂ
  topBeta : Fin 3 → ℂ
  products : (A 0).submatrix id (geometricColumnSelection W R O) =
    geometricProductMatrix (1/4) (1/4) (factor O * rho O ^ 2)
      simpleP simpleQ topP topQ topBeta

namespace OneNodePlumbingData
variable {X : Type*} {l : Filter X}
def scale (p : OneNodePlumbingData X l) (x : X) : ℝ := neckScale p.m (p.z x)
def length (p : OneNodePlumbingData X l) (x : X) : ℝ := neckLength p.m (p.z x)
def gram (p : OneNodePlumbingData X l) (x : X) := sourceHodgeGram (p.H x)
def normalizer (p : OneNodePlumbingData X l) (x : X) := sourceHodgeNormalizer p.toric (p.scale x)
def limitGram (p : OneNodePlumbingData X l) := sourceHodgeLimitGram p.toric p.κ p.h p.H₀
def limitMap (p : OneNodePlumbingData X l) := stableLimitMatrix (sourceHodgeWeight p.toric) (p.A 0)

theorem scale_pos (p : OneNodePlumbingData X l) (x : X) : 0 < p.scale x :=
  neckScale_pos p.m p.hm (p.z x) (p.neck x).1 (p.neck x).2

theorem scale_sq (p : OneNodePlumbingData X l) (x : X) : p.scale x ^ 2 = p.length x :=
  neckScale_sq p.m p.hm (p.z x)

theorem length_tendsto (p : OneNodePlumbingData X l) : Tendsto p.length l atTop :=
  neckLength_tendsto p.z p.hz p.m p.hm

theorem gram_posDef (p : OneNodePlumbingData X l) (x : X) : (p.gram x).PosDef :=
  sourceHodgeGram_posDef (p.H x) (p.metricPos x)

theorem limitGram_posDef (p : OneNodePlumbingData X l) : p.limitGram.PosDef :=
  sourceHodgeLimitGram_posDef p.toric p.κ p.h p.H₀ p.κpos p.hpos p.boundedPos

theorem gram_limit (p : OneNodePlumbingData X l) :
    Tendsto (fun x => basisCongruence (p.gram x) (p.normalizer x)) l (𝓝 p.limitGram) := by
  have hs : ∀ x, (p.normalizer x).conjTranspose = p.normalizer x := by
    intro x
    rw [normalizer, sourceHodgeNormalizer_eq_diagonal]
    exact columnNormalizer_star (p.scale x) (sourceHodgeWeight p.toric)
  have hl := sourceHodgeGram_normalized_limit p.toric p.scale p.κ p.h p.H p.B p.B₀ p.H₀
    ((neckScale_tendsto p.m p.hm).comp p.hz) p.ordinary p.remainder p.regular p.bounded
  change Tendsto (fun x => p.normalizer x * p.gram x * p.normalizer x) l (𝓝 p.limitGram) at hl
  simpa only [basisCongruence,hs] using hl

/-- The old conditional weighted-matrix theorem is now consumed with limits,
positivity and the surviving six-product minor all derived from primitive data. -/
theorem metric_profile (p : OneNodePlumbingData X l) :
    MetricProfileConclusion l (fun x => p.A (p.z x)) p.gram p.scale p.limitMap p.limitGram 2 := by
  have hn : ∀ x, p.normalizer x = columnNormalizer (p.scale x) (sourceHodgeWeight p.toric) := by
    intro x
    exact sourceHodgeNormalizer_eq_diagonal p.toric (p.scale x)
  have hz : ∀ j, sourceHodgeWeight p.toric j < 2 → p.A 0 5 j = 0 := by
    intro j hj
    rw [p.doubleProduct]
    exact sourceDoubleCoefficient_zero_of_weight_lt_two p.factor p.toric p.rho j hj
  have hA := normalized_multiplication_limit p.z p.hz p.m p.hm (sourceHodgeWeight p.toric)
    (sourceHodgeWeight_le_two p.toric) p.A p.holomorphic hz p.scale_pos
  have hweight : ∀ j, sourceHodgeWeight p.toric (geometricColumnSelection p.W p.R p.O j) =
      if j = 5 then 2 else 0 := by
    intro j
    have he := congrFun (geometricColumnSelection_weights p.toric p.W p.R p.O p.Wtag p.Rtag p.Otag) j
    change sourceHodgeWeight p.toric _ = _ at he
    fin_cases j <;> simpa using he
  have hminor := stableLimit_selected_isUnit (sourceHodgeWeight p.toric) (p.A 0)
    (geometricColumnSelection p.W p.R p.O) hweight (1/4) (1/4)
    (p.factor p.O * p.rho p.O ^ 2) p.simpleP p.simpleQ p.topP p.topQ p.topBeta p.products
    (by norm_num) (by norm_num) (mul_ne_zero p.factorNonzero (pow_ne_zero _ p.residueNonzero))
  apply full_delta0_metric_asymptotics (fun x => p.A (p.z x)) p.gram p.normalizer
    p.scale p.limitMap p.limitGram
  · intro x; rw [hn]; exact columnNormalizer_isUnit _ (p.scale_pos x) _
  · intro x; rw [hn]; exact columnNormalizer_star _ _
  · exact Filter.Eventually.of_forall p.scale_pos
  · simpa only [hn,scale,limitMap] using hA
  · simpa only [basisCongruence,hn,columnNormalizer_star] using p.gram_limit
  · exact p.limitGram_posDef
  · exact hminor

/-- The source logarithmic exponent 45 follows from the actual thirty
ordinary Hodge blocks, not from an assigned source determinant asymptotic. -/
theorem source_expansion (p : OneNodePlumbingData X l) :
    LogExpansion l p.length (fun x => Real.log (determinantNorm (p.gram x))) 0 45 := by
  apply source_log_expansion_of_normalized_gram p.length p.length_tendsto p.gram
    p.normalizer p.limitGram (Filter.Eventually.of_forall p.gram_posDef) p.limitGram_posDef
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have he : Real.sqrt (p.length x) = p.scale x := by
      rw [← p.scale_sq, Real.sqrt_sq (p.scale_pos x).le]
    rw [he]
    exact sourceHodgeNormalizer_det p.toric (p.scale x) p.count
  · exact p.gram_limit

/-- The quotient exponent 1 follows from the full packet metric profile. -/
theorem quotient_expansion (p : OneNodePlumbingData X l) :
    LogExpansion l p.length
      (fun x => Real.log (determinantQuotientNorm (quotientCometric (p.A (p.z x)) (p.gram x))))
      0 1 := by
  have hp := p.metric_profile
  have hlog := hp.2.2.2
  apply logExpansion_of_remainder_limit
    (r := -(1/2 : ℝ) * Real.log (quotientCometric p.limitMap p.limitGram).det.re)
  simpa only [zero_mul,sub_zero,one_mul,←p.scale_sq,Real.log_pow] using hlog
end OneNodePlumbingData

def oneNodeKernelIndexEquiv : Fin 189 ≃ (Fin 183 ⊕ Fin 6) :=
  (finSumFinEquiv : (Fin 183 ⊕ Fin 6) ≃ Fin (183 + 6)).symm

/-- Passing from the produced full-packet metrics to an actual adapted
kernel frame retains the bounded determinant of that frame. The only frame
inputs are the geometric coordinate identities and its nonvanishing limit. -/
theorem one_node_induced_kernel_from_plumbing {X : Type*} {l : Filter X}
    (p : OneNodePlumbingData X l)
    (K : X → Matrix (Fin 183) (Fin 183) ℂ)
    (C : X → Matrix (Fin 183) (Fin 6) ℂ) (T : X → Matrix (Fin 6) (Fin 6) ℂ)
    (U : X → Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (U₀ : Matrix (Fin 183 ⊕ Fin 6) (Fin 183 ⊕ Fin 6) ℂ)
    (hU : ∀ x, IsUnit (U x)) (hU₀ : U₀.det ≠ 0)
    (hUlim : Tendsto U l (𝓝 U₀))
    (hprojection : ∀ x, (p.A (p.z x)).submatrix id
      oneNodeKernelIndexEquiv.symm * U x = targetProjection)
    (hframe : ∀ x, basisCongruence
      (Matrix.reindex oneNodeKernelIndexEquiv oneNodeKernelIndexEquiv (p.gram x)) (U x) =
        adaptedSourceGram (K x) (C x) (T x)) :
    LogExpansion l p.length (fun x => Real.log (determinantNorm (K x))) 0 44 ∧
      (∀ eps : ℝ, 0 < eps → ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ x in l, -eps * p.length x - B ≤ -Real.log (determinantNorm (K x))) ∧
      (∀ x, Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
        ((p.A (p.z x)).submatrix id
          oneNodeKernelIndexEquiv.symm))) = 183) := by
  let e : Fin 189 ≃ (Fin 183 ⊕ Fin 6) := oneNodeKernelIndexEquiv
  let G := fun x => Matrix.reindex e e (p.gram x)
  have hG : ∀ x, (G x).PosDef := fun x => reindex_posDef e (p.gram x) (p.gram_posDef x)
  have hs : LogExpansion l p.length (fun x => Real.log (determinantNorm (G x))) 0 45 := by
    simpa only [G, determinantNorm_eq_sqrt,Matrix.det_reindex_self] using p.source_expansion
  have hsU := source_log_expansion_under_frame p.length G U U₀ hU₀ hUlim
    (Filter.Eventually.of_forall hG) hs
  have hsactual : LogExpansion l p.length
      (fun x => Real.log (determinantNorm (adaptedSourceGram (K x) (C x) (T x)))) 0 45 := by
    simpa only [G,e,hframe] using hsU
  have hH : ∀ x, (adaptedSourceGram (K x) (C x) (T x)).PosDef := by
    intro x
    rw [←hframe x]
    exact (hG x).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr (hU x))
  have hq : ∀ x, adaptedQuotientCometric (K x) (C x) (T x) =
      quotientCometric (p.A (p.z x)) (p.gram x) := by
    intro x
    unfold adaptedQuotientCometric
    rw [←hprojection x,←hframe x]
    rw [quotientCometric_source_frame _ _ _ (hU x)]
    exact quotientCometric_source_reindex (p.A (p.z x)) (p.gram x) e
  have hqe : LogExpansion l p.length
      (fun x => Real.log (determinantQuotientNorm (adaptedQuotientCometric (K x) (C x) (T x))))
      0 1 := by
    simpa only [hq] using p.quotient_expansion
  have hk := one_node_kernel_log_expansion p.length K C T
    (Filter.Eventually.of_forall hH) hsactual hqe
  refine ⟨hk, fun eps heps => one_node_kernel_sublinear_lower p.length _
    p.length_tendsto hk eps heps, ?_⟩
  intro x
  exact one_node_actual_kernel_finrank _ (U x) (hU x) (hprojection x)

end ArithCoh.Parshin.PrymOneNodeRealization
