module

public import RequestProject.FiniteHermitian.OrthogonalBlocks
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-!
# Actual finite positive spectral cutoffs and repeated complex copies

For finite real spectral data, the cutoff selects exactly the indices satisfying
`0 < lam j ∧ lam j ≤ R`. It reindexes this subtype using `Fintype.equivFin` and
uses the actual diagonal linear equivalence from `OrthogonalBlocks`. Its norm
is the transported norm of the actual exterior/tensor acyclic determinant map.
The norm and squared norm are stated separately.

The zero-extension map into the full diagonal two-term complex is an isometry
and commutes with the differentials. The full differential need not be invertible.
This is a finite spectral subcomplex; no geometric Dolbeault cutoff or analytic
spectral theorem is asserted.

For a finite set of labels `sigma`, a natural-number weight `w sigma` is realized
by `w sigma` distinct complex copies, each retaining all `n sigma` complex
spectral indices. The weighted formula is derived from this actual larger
diagonal complex. Such labels can record arithmetic embeddings, but the result
does not identify repeated complex copies with conjugation-fixed arithmetic
fibres, and does not assert a formula for real Gaussian volumes.
-/

@[expose] public section
noncomputable section

open scoped BigOperators Classical

namespace ArithCoh.FiniteHermitian

section FiniteIndex

variable {ι : Type*} [Fintype ι]

/-- Reindex finite positive spectral data, then construct its actual diagonal
differential. The index equivalence is not a supplied determinant factor. -/
def finiteSpectralDifferential (lam : ι → ℝ) (hlam : ∀ j, 0 < lam j) :
    EuclideanSpace ℂ (Fin (Fintype.card ι)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (Fintype.card ι)) :=
  spectralDifferential (fun i => lam ((Fintype.equivFin ι).symm i))
    (fun i => hlam ((Fintype.equivFin ι).symm i))

@[simp]
theorem finiteSpectralDifferential_apply (lam : ι → ℝ)
    (hlam : ∀ j, 0 < lam j)
    (x : EuclideanSpace ℂ (Fin (Fintype.card ι)))
    (i : Fin (Fintype.card ι)) :
    finiteSpectralDifferential lam hlam x i =
      (Real.sqrt (lam ((Fintype.equivFin ι).symm i)) : ℂ) * x i := rfl

/-- Determinant of the reindexed actual differential. -/
theorem differentialDeterminant_finiteSpectral (lam : ι → ℝ)
    (hlam : ∀ j, 0 < lam j) :
    differentialDeterminant
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ).toBasis
        (finiteSpectralDifferential lam hlam) =
      ∏ j, (Real.sqrt (lam j) : ℂ) := by
  rw [finiteSpectralDifferential, spectralDifferential,
    differentialDeterminant_diagonal]
  exact (Fintype.equivFin ι).symm.prod_comp (fun j => (Real.sqrt (lam j) : ℂ))

theorem transportedAcyclicNorm_finiteSpectral (lam : ι → ℝ)
    (hlam : ∀ j, 0 < lam j) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ)
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ)
        (finiteSpectralDifferential lam hlam) 1 =
      (∏ j, Real.sqrt (lam j))⁻¹ := by
  rw [finiteSpectralDifferential, transportedAcyclicNorm_spectral]
  congr 1
  exact (Fintype.equivFin ι).symm.prod_comp (fun j => Real.sqrt (lam j))

theorem transportedAcyclicNorm_finiteSpectral_sq (lam : ι → ℝ)
    (hlam : ∀ j, 0 < lam j) :
    (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ)
        (EuclideanSpace.basisFun (Fin (Fintype.card ι)) ℂ)
        (finiteSpectralDifferential lam hlam) 1) ^ 2 =
      (∏ j, lam j)⁻¹ := by
  rw [finiteSpectralDifferential, transportedAcyclicNorm_spectral_sq]
  congr 1
  exact (Fintype.equivFin ι).symm.prod_comp lam

end FiniteIndex

section Cutoff

variable {n : ℕ}

/-- Selected indices retain their original multiplicities, including repeated
eigenvalues at distinct indices. Zero and negative entries are excluded. -/
abbrev SpectralCutoffIndex (lam : Fin n → ℝ) (R : ℝ) :=
  {j : Fin n // 0 < lam j ∧ lam j ≤ R}

abbrev spectralCutoffRank (lam : Fin n → ℝ) (R : ℝ) : ℕ :=
  Fintype.card (SpectralCutoffIndex lam R)

/-- The actual invertible differential of the finite positive cutoff. -/
def spectralCutoffDifferential (lam : Fin n → ℝ) (R : ℝ) :
    EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)) :=
  finiteSpectralDifferential (fun j : SpectralCutoffIndex lam R => lam j.val)
    (fun j => j.property.1)

@[simp]
theorem spectralCutoffDifferential_apply (lam : Fin n → ℝ) (R : ℝ)
    (x : EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)))
    (i : Fin (spectralCutoffRank lam R)) :
    spectralCutoffDifferential lam R x i =
      (Real.sqrt (lam ((Fintype.equivFin (SpectralCutoffIndex lam R)).symm i).val) :
        ℂ) * x i := rfl

/-- The determinant belongs to the actual cutoff differential. -/
theorem differentialDeterminant_cutoff (lam : Fin n → ℝ) (R : ℝ) :
    differentialDeterminant
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ).toBasis
        (spectralCutoffDifferential lam R) =
      ∏ j : SpectralCutoffIndex lam R, (Real.sqrt (lam j.val) : ℂ) :=
  differentialDeterminant_finiteSpectral _ _

/-- Each selected complex index contributes one inverse square root to the
transported norm of `1` under the actual acyclic determinant map. -/
theorem transportedAcyclicNorm_cutoff (lam : Fin n → ℝ) (R : ℝ) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ)
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ)
        (spectralCutoffDifferential lam R) 1 =
      ∏ j : SpectralCutoffIndex lam R, (Real.sqrt (lam j.val))⁻¹ := by
  rw [spectralCutoffDifferential, transportedAcyclicNorm_finiteSpectral,
    Finset.prod_inv_distrib]

/-- The squared norm has a full inverse spectral entry at each selected index. -/
theorem transportedAcyclicNorm_cutoff_sq (lam : Fin n → ℝ) (R : ℝ) :
    (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ)
        (EuclideanSpace.basisFun (Fin (spectralCutoffRank lam R)) ℂ)
        (spectralCutoffDifferential lam R) 1) ^ 2 =
      ∏ j : SpectralCutoffIndex lam R, (lam j.val)⁻¹ := by
  rw [spectralCutoffDifferential, transportedAcyclicNorm_finiteSpectral_sq,
    Finset.prod_inv_distrib]

/-- The full diagonal linear differential exists without positivity or
invertibility assumptions. Nonpositive entries have zero square-root entry. -/
def fullSpectralDifferential (lam : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (fun j => (Real.sqrt (lam j) : ℂ) * x j)
  map_add' x y := by
    ext j
    exact mul_add _ _ _
  map_smul' c x := by
    ext j
    exact mul_left_comm _ _ _

@[simp]
theorem fullSpectralDifferential_apply (lam : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    fullSpectralDifferential lam x j = (Real.sqrt (lam j) : ℂ) * x j := rfl

/-- Zero-extension in the standard orthonormal bases. The same inclusion is
used in both cochain degrees of the finite two-term complexes. -/
def spectralCutoffInclusion (lam : Fin n → ℝ) (R : ℝ) :
    EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (fun j =>
    if hj : 0 < lam j ∧ lam j ≤ R then
      x (Fintype.equivFin (SpectralCutoffIndex lam R) ⟨j, hj⟩)
    else 0)
  map_add' x y := by
    ext j
    by_cases hj : 0 < lam j ∧ lam j ≤ R <;> simp [hj]
  map_smul' c x := by
    ext j
    by_cases hj : 0 < lam j ∧ lam j ≤ R <;> simp [hj]

@[simp]
theorem spectralCutoffInclusion_apply (lam : Fin n → ℝ) (R : ℝ)
    (x : EuclideanSpace ℂ (Fin (spectralCutoffRank lam R))) (j : Fin n) :
    spectralCutoffInclusion lam R x j =
      if hj : 0 < lam j ∧ lam j ≤ R then
        x (Fintype.equivFin (SpectralCutoffIndex lam R) ⟨j, hj⟩)
      else 0 := rfl

@[simp]
theorem spectralCutoffInclusion_apply_selected (lam : Fin n → ℝ) (R : ℝ)
    (x : EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)))
    (j : SpectralCutoffIndex lam R) :
    spectralCutoffInclusion lam R x j.val =
      x (Fintype.equivFin (SpectralCutoffIndex lam R) j) := by
  simp [spectralCutoffInclusion_apply, j.property]

theorem spectralCutoffInclusion_injective (lam : Fin n → ℝ) (R : ℝ) :
    Function.Injective (spectralCutoffInclusion lam R) := by
  intro x y h
  ext i
  have hi := congrArg
    (fun v : EuclideanSpace ℂ (Fin n) =>
      v ((Fintype.equivFin (SpectralCutoffIndex lam R)).symm i).val) h
  simpa only [spectralCutoffInclusion_apply_selected, Equiv.apply_symm_apply] using hi

/-- The squared-coordinate sums are equal: zero-extension contributes zero
off the cutoff, and `Fintype.equivFin` just reindexes the selected coordinates. -/
theorem spectralCutoffInclusion_norm_sq (lam : Fin n → ℝ) (R : ℝ)
    (x : EuclideanSpace ℂ (Fin (spectralCutoffRank lam R))) :
    ‖spectralCutoffInclusion lam R x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    (∑ j : Fin n, ‖spectralCutoffInclusion lam R x j‖ ^ 2) =
        ∑ j : SpectralCutoffIndex lam R,
          ‖x (Fintype.equivFin (SpectralCutoffIndex lam R) j)‖ ^ 2 := by
      symm
      refine Fintype.sum_of_injective
        (fun j : SpectralCutoffIndex lam R => j.val) Subtype.val_injective _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (0 < lam j ∧ lam j ≤ R) := by
          intro hp
          exact hj ⟨⟨j, hp⟩, rfl⟩
        simp [spectralCutoffInclusion_apply, hj']
      · intro j
        rw [spectralCutoffInclusion_apply_selected]
    _ = ∑ i : Fin (spectralCutoffRank lam R), ‖x i‖ ^ 2 :=
      (Fintype.equivFin (SpectralCutoffIndex lam R)).sum_comp (fun i => ‖x i‖ ^ 2)

/-- The cutoff's standard Hermitian norm is the norm inherited through the
actual inclusion into the full Euclidean space. -/
@[simp]
theorem spectralCutoffInclusion_norm (lam : Fin n → ℝ) (R : ℝ)
    (x : EuclideanSpace ℂ (Fin (spectralCutoffRank lam R))) :
    ‖spectralCutoffInclusion lam R x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (spectralCutoffInclusion_norm_sq lam R x)

/-- Bundle exactly the same cutoff linear map as a complex linear isometry. -/
def spectralCutoffIsometry (lam : Fin n → ℝ) (R : ℝ) :
    EuclideanSpace ℂ (Fin (spectralCutoffRank lam R)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin n) where
  toLinearMap := spectralCutoffInclusion lam R
  norm_map' := spectralCutoffInclusion_norm lam R

@[simp]
theorem spectralCutoffIsometry_toLinearMap (lam : Fin n → ℝ) (R : ℝ) :
    (spectralCutoffIsometry lam R).toLinearMap = spectralCutoffInclusion lam R := rfl

/-- The cutoff inclusion commutes with the actual differentials, so it gives
a literal finite spectral subcomplex of the full diagonal two-term complex. -/
theorem spectralCutoffInclusion_intertwines (lam : Fin n → ℝ) (R : ℝ) :
    (fullSpectralDifferential lam).comp (spectralCutoffInclusion lam R) =
      (spectralCutoffInclusion lam R).comp
        (spectralCutoffDifferential lam R).toLinearMap := by
  ext x j
  by_cases hj : 0 < lam j ∧ lam j ≤ R <;>
    simp [LinearMap.comp_apply, fullSpectralDifferential_apply,
      spectralCutoffInclusion_apply, spectralCutoffDifferential_apply, hj]

end Cutoff

section WeightedCopies

variable {σ : Type*} [Fintype σ]

/-- `Fin (w sigma)` indexes distinct complex copies, while `Fin (n sigma)`
indexes the complex spectral multiplicities within each copy. -/
abbrev WeightedComplexIndex (w n : σ → ℕ) :=
  (sigma : σ) × (Fin (w sigma) × Fin (n sigma))

abbrev weightedComplexRank (w n : σ → ℕ) : ℕ :=
  Fintype.card (WeightedComplexIndex w n)

theorem weightedComplexRank_eq (w n : σ → ℕ) :
    weightedComplexRank w n = ∑ sigma, w sigma * n sigma := by
  simp [weightedComplexRank, WeightedComplexIndex, Fintype.card_sigma,
    Fintype.card_prod]

/-- Regroup the explicitly indexed copies; no norm factor is postulated. -/
theorem prod_weightedComplexIndex {M : Type*} [CommMonoid M]
    (w n : σ → ℕ) (a : (sigma : σ) → Fin (n sigma) → M) :
    (∏ k : WeightedComplexIndex w n, a k.1 k.2.2) =
      ∏ sigma, (∏ j, a sigma j) ^ w sigma := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro sigma hsigma
  rw [Fintype.prod_prod_type]
  exact Fin.prod_const (w sigma) (∏ j, a sigma j)

/-- The actual spectral differential of the weighted complex direct sum,
reindexed to `Fin (weightedComplexRank w n)` by `Fintype.equivFin`. -/
def weightedSpectralDifferential (w n : σ → ℕ)
    (lam : (sigma : σ) → Fin (n sigma) → ℝ)
    (hlam : ∀ sigma j, 0 < lam sigma j) :
    EuclideanSpace ℂ (Fin (weightedComplexRank w n)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (weightedComplexRank w n)) :=
  finiteSpectralDifferential
    (fun k : WeightedComplexIndex w n => lam k.1 k.2.2)
    (fun k => hlam k.1 k.2.2)

/-- The weighted determinant is computed from the same actual diagonal map. -/
theorem differentialDeterminant_weightedSpectral (w n : σ → ℕ)
    (lam : (sigma : σ) → Fin (n sigma) → ℝ)
    (hlam : ∀ sigma j, 0 < lam sigma j) :
    differentialDeterminant
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ).toBasis
        (weightedSpectralDifferential w n lam hlam) =
      ∏ sigma, (∏ j, (Real.sqrt (lam sigma j) : ℂ)) ^ w sigma := by
  rw [weightedSpectralDifferential, differentialDeterminant_finiteSpectral]
  exact prod_weightedComplexIndex w n (fun sigma j => (Real.sqrt (lam sigma j) : ℂ))

/-- One inverse square root per complex spectral index, repeated exactly
`w sigma` times at the label `sigma`. -/
theorem transportedAcyclicNorm_weightedSpectral (w n : σ → ℕ)
    (lam : (sigma : σ) → Fin (n sigma) → ℝ)
    (hlam : ∀ sigma j, 0 < lam sigma j) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (weightedSpectralDifferential w n lam hlam) 1 =
      (∏ sigma, (∏ j, Real.sqrt (lam sigma j)) ^ w sigma)⁻¹ := by
  rw [weightedSpectralDifferential, transportedAcyclicNorm_finiteSpectral]
  congr 1
  exact prod_weightedComplexIndex w n (fun sigma j => Real.sqrt (lam sigma j))

/-- Separately, the squared norm is the inverse weighted product of the
positive spectral entries themselves. -/
theorem transportedAcyclicNorm_weightedSpectral_sq (w n : σ → ℕ)
    (lam : (sigma : σ) → Fin (n sigma) → ℝ)
    (hlam : ∀ sigma j, 0 < lam sigma j) :
    (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (weightedSpectralDifferential w n lam hlam) 1) ^ 2 =
      (∏ sigma, (∏ j, lam sigma j) ^ w sigma)⁻¹ := by
  rw [weightedSpectralDifferential, transportedAcyclicNorm_finiteSpectral_sq]
  congr 1
  exact prod_weightedComplexIndex w n lam

/-- The weighted result also equals the product of the actual transported
norms of the individual complex fibres, with the declared copy weights. -/
theorem transportedAcyclicNorm_weightedSpectral_as_fibres (w n : σ → ℕ)
    (lam : (sigma : σ) → Fin (n sigma) → ℝ)
    (hlam : ∀ sigma j, 0 < lam sigma j) :
    transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (EuclideanSpace.basisFun (Fin (weightedComplexRank w n)) ℂ)
        (weightedSpectralDifferential w n lam hlam) 1 =
      ∏ sigma, (transportedAcyclicNorm
        (EuclideanSpace.basisFun (Fin (n sigma)) ℂ)
        (EuclideanSpace.basisFun (Fin (n sigma)) ℂ)
        (spectralDifferential (lam sigma) (hlam sigma)) 1) ^ w sigma := by
  rw [transportedAcyclicNorm_weightedSpectral]
  simp_rw [transportedAcyclicNorm_spectral]
  rw [← Finset.prod_inv_distrib]
  simp only [inv_pow]

end WeightedCopies

end ArithCoh.FiniteHermitian
