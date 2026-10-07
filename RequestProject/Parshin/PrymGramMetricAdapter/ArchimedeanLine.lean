import RequestProject.Parshin.PrymGramMetricAdapter.CohomologyMetric
import RequestProject.Parshin.PrymGramMetricAdapter.BasisGram
import RequestProject.Parshin.MetrizedLine

set_option autoImplicit false

noncomputable section

open scoped BigOperators nonZeroDivisors ComplexOrder
open NumberField

namespace ArithCoh.Parshin.PrymGramMetricAdapter


variable {K ι₀ ι₁ : Type*} [Field K] [NumberField K]
  [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]

/-- An actual fractional lattice with the measured determinant-of-cohomology
Gram metric at every infinite place. -/
def ofCohomologyGrams (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (G₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ) : MetrizedFractionalLine K where
  lattice := I
  lattice_ne_zero := hI
  logMetric w := cohomologyGramLog (G₀ w) (G₁ w)


@[simp] theorem ofCohomologyGrams_logMetric
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (G₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ) (w : InfinitePlace K) :
    (ofCohomologyGrams I hI G₀ G₁).logMetric w =
      cohomologyGramLog (G₀ w) (G₁ w) := rfl

theorem ofCohomologyGrams_degree
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (G₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ) :
    (ofCohomologyGrams I hI G₀ G₁).degree =
      -Real.log (FractionalIdeal.absNorm I : ℝ) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * cohomologyGramLog (G₀ w) (G₁ w) := rfl

/-- The half-determinant formula uses the supplied positive-definite Gram
matrices in both cohomological degrees. -/
theorem ofCohomologyGrams_degree_det
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (G₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ)
    (h₀ : ∀ w, (G₀ w).PosDef) (h₁ : ∀ w, (G₁ w).PosDef) :
    (ofCohomologyGrams I hI G₀ G₁).degree =
      -Real.log (FractionalIdeal.absNorm I : ℝ) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ((1 / 2) * Real.log (G₀ w).det.re - (1 / 2) * Real.log (G₁ w).det.re) := by
  rw [ofCohomologyGrams_degree]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [cohomology_gram_log_formula (h₀ w) (h₁ w)]


section ActualBases

variable {V₀ V₁ : InfinitePlace K → Type*}
  [∀ w, NormedAddCommGroup (V₀ w)] [∀ w, InnerProductSpace ℂ (V₀ w)]
  [∀ w, NormedAddCommGroup (V₁ w)] [∀ w, InnerProductSpace ℂ (V₁ w)]

/-- Produce the metrics from actual inner products of actual cohomology bases
at each infinite place. -/
def ofCohomologyBases (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (b₀ : ∀ w, Module.Basis ι₀ ℂ (V₀ w))
    (b₁ : ∀ w, Module.Basis ι₁ ℂ (V₁ w)) : MetrizedFractionalLine K :=
  ofCohomologyGrams I hI (fun w => Matrix.gram ℂ (b₀ w))
    (fun w => Matrix.gram ℂ (b₁ w))

theorem ofCohomologyBases_norm_pos
    (b₀ : ∀ w, Module.Basis ι₀ ℂ (V₀ w))
    (b₁ : ∀ w, Module.Basis ι₁ ℂ (V₁ w)) (w : InfinitePlace K) :
    0 < cohomologyGramNorm (Matrix.gram ℂ (b₀ w)) (Matrix.gram ℂ (b₁ w)) :=
  cohomology_gram_norm_pos (basisGram_posDef (b₀ w)) (basisGram_posDef (b₁ w))

theorem ofCohomologyBases_degree_det
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (b₀ : ∀ w, Module.Basis ι₀ ℂ (V₀ w))
    (b₁ : ∀ w, Module.Basis ι₁ ℂ (V₁ w)) :
    (ofCohomologyBases I hI b₀ b₁).degree =
      -Real.log (FractionalIdeal.absNorm I : ℝ) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ((1 / 2) * Real.log (Matrix.gram ℂ (b₀ w)).det.re -
            (1 / 2) * Real.log (Matrix.gram ℂ (b₁ w)).det.re) :=
  ofCohomologyGrams_degree_det I hI _ _
    (fun w => basisGram_posDef (b₀ w)) (fun w => basisGram_posDef (b₁ w))

end ActualBases


/-- A supplied measured comparison or acyclic determinant term changes the
metric. Its geometric origin is separate data. -/
def withDeterminantCorrection (L : MetrizedFractionalLine K)
    (correction : InfinitePlace K → ℝ) : MetrizedFractionalLine K where
  lattice := L.lattice
  lattice_ne_zero := L.lattice_ne_zero
  logMetric w := L.logMetric w + correction w

@[simp] theorem withDeterminantCorrection_logMetric (L : MetrizedFractionalLine K)
    (correction : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    (withDeterminantCorrection L correction).logMetric w =
      L.logMetric w + correction w := rfl

/-- The measured correction contributes with the arithmetic-degree sign and
the actual infinite-place multiplicities. -/
theorem withDeterminantCorrection_degree (L : MetrizedFractionalLine K)
    (correction : InfinitePlace K → ℝ) :
    (withDeterminantCorrection L correction).degree =
      L.degree - ∑ w : InfinitePlace K, (w.mult : ℝ) * correction w := by
  unfold MetrizedFractionalLine.degree withDeterminantCorrection
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring


/-- A rational reframe requires both the divided coordinate lattice and the
logarithmic shift of the actual new cohomology Gram metric. -/
theorem ofCohomologyGrams_reframe_iff
    (I J : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (G₀ G₀' : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ G₁' : InfinitePlace K → Matrix ι₁ ι₁ ℂ) (c : K) (hc : c ≠ 0) :
    ofCohomologyGrams J hJ G₀' G₁' =
        (ofCohomologyGrams I hI G₀ G₁).reframe c hc ↔
      J = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹ ∧
        ∀ w : InfinitePlace K, cohomologyGramLog (G₀' w) (G₁' w) =
          cohomologyGramLog (G₀ w) (G₁ w) + Real.log (w c) := by
  constructor
  · intro h
    constructor
    · exact congrArg MetrizedFractionalLine.lattice h
    · intro w
      exact congrFun (congrArg MetrizedFractionalLine.logMetric h) w
  · rintro ⟨hJ, hmetric⟩
    unfold ofCohomologyGrams MetrizedFractionalLine.reframe
      MetrizedFractionalLine.tensor MetrizedFractionalLine.coordinateLine
    dsimp only
    cases hJ
    congr 1
    exact funext hmetric


/-- Once the actual lattice and Gram metric give a rational reframe, its
degree invariance follows from the proved number-field product formula. -/
theorem ofCohomologyGrams_reframe_degree
    (I J : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (G₀ G₀' : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ G₁' : InfinitePlace K → Matrix ι₁ ι₁ ℂ) (c : K) (hc : c ≠ 0)
    (hlattice : J = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹)
    (hmetric : ∀ w : InfinitePlace K, cohomologyGramLog (G₀' w) (G₁' w) =
      cohomologyGramLog (G₀ w) (G₁ w) + Real.log (w c)) :
    (ofCohomologyGrams J hJ G₀' G₁').degree =
      (ofCohomologyGrams I hI G₀ G₁).degree := by
  rw [(ofCohomologyGrams_reframe_iff I J hI hJ G₀ G₀' G₁ G₁' c hc).mpr
    ⟨hlattice, hmetric⟩]
  exact MetrizedFractionalLine.reframe_degree _ c hc

/-- Measured full-matrix frame changes produce a rational reframe when their
determinant quotient is the actual place embedding of the rational section. -/
theorem ofCohomologyGrams_reframe_congruence
    (I J : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (G₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (G₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ)
    (U₀ : InfinitePlace K → Matrix ι₀ ι₀ ℂ)
    (U₁ : InfinitePlace K → Matrix ι₁ ι₁ ℂ)
    (h₀ : ∀ w, (G₀ w).PosDef) (h₁ : ∀ w, (G₁ w).PosDef)
    (hU₀ : ∀ w, (U₀ w).det ≠ 0) (hU₁ : ∀ w, (U₁ w).det ≠ 0)
    (c : K) (hc : c ≠ 0)
    (hlattice : J = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹)
    (hdet : ∀ w : InfinitePlace K, (U₀ w).det / (U₁ w).det = w.embedding c) :
    ofCohomologyGrams J hJ (fun w => basisCongruence (G₀ w) (U₀ w))
        (fun w => basisCongruence (G₁ w) (U₁ w)) =
      (ofCohomologyGrams I hI G₀ G₁).reframe c hc := by
  apply (ofCohomologyGrams_reframe_iff I J hI hJ G₀ _ G₁ _ c hc).mpr
  refine ⟨hlattice, fun w => ?_⟩
  exact cohomology_gram_log_embedding_congruence w (h₀ w) (h₁ w)
    (U₀ w) (U₁ w) (hU₀ w) (hU₁ w) (hdet w)

section ActualBasisReframe

variable {V₀ V₁ : InfinitePlace K → Type*}
  [∀ w, NormedAddCommGroup (V₀ w)] [∀ w, InnerProductSpace ℂ (V₀ w)]
  [∀ w, NormedAddCommGroup (V₁ w)] [∀ w, InnerProductSpace ℂ (V₁ w)]

/-- For actual bases, nonzero coordinate determinants and Gram covariance
are derived; the embedding/lattice coherence remains explicit arithmetic data. -/
theorem ofCohomologyBases_reframe
    (I J : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (b₀ c₀ : ∀ w, Module.Basis ι₀ ℂ (V₀ w))
    (b₁ c₁ : ∀ w, Module.Basis ι₁ ℂ (V₁ w)) (c : K) (hc : c ≠ 0)
    (hlattice : J = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹)
    (hdet : ∀ w : InfinitePlace K,
      ((b₀ w).toMatrix (c₀ w)).det / ((b₁ w).toMatrix (c₁ w)).det = w.embedding c) :
    ofCohomologyBases J hJ c₀ c₁ = (ofCohomologyBases I hI b₀ b₁).reframe c hc := by
  apply (ofCohomologyGrams_reframe_iff I J hI hJ _ _ _ _ c hc).mpr
  refine ⟨hlattice, fun w => ?_⟩
  rw [cohomology_basis_log_change (b₀ w) (c₀ w) (b₁ w) (c₁ w),
    hdet w, NumberField.InfinitePlace.norm_embedding_eq]

theorem ofCohomologyBases_reframe_degree
    (I J : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (b₀ c₀ : ∀ w, Module.Basis ι₀ ℂ (V₀ w))
    (b₁ c₁ : ∀ w, Module.Basis ι₁ ℂ (V₁ w)) (c : K) (hc : c ≠ 0)
    (hlattice : J = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹)
    (hdet : ∀ w : InfinitePlace K,
      ((b₀ w).toMatrix (c₀ w)).det / ((b₁ w).toMatrix (c₁ w)).det = w.embedding c) :
    (ofCohomologyBases J hJ c₀ c₁).degree = (ofCohomologyBases I hI b₀ b₁).degree := by
  rw [ofCohomologyBases_reframe I J hI hJ b₀ c₀ b₁ c₁ c hc hlattice hdet]
  exact MetrizedFractionalLine.reframe_degree _ c hc

end ActualBasisReframe

end ArithCoh.Parshin.PrymGramMetricAdapter
