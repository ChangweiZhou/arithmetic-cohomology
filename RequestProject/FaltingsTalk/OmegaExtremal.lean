import RequestProject.FaltingsTalk.ArakelovTwist
import RequestProject.FaltingsTalk.DirichletEnergy
import FaltingsRRActualCanonicalDegree

/-! # Faltings talk §2, M3(c): `ω²` is MAXIMAL at the Arakelov density

Base: the repo's `ω̂² = (canonPair X).pair K̂ K̂` at `μ_can = μ_Ar` (`K̂ = faltingsCanonicalOmegaHat`,
the `ω²` of Theorems 5/6). For densities `A'_w` on the `X_w`, with `φ_w` the potentials of
`ν_w − μ_can,w` (`DensityPoisson`), the residue metric of `A'` on `ω` is
`‖·‖_{A'} = ‖·‖_can · e^{−f}`, `f_w = 2φ_w − c_w` (`omegaTwist_metric`, from M1). So
`ω_ν² := twistPair K̂ K̂ f f` (the extension of M3(a)). We prove:

* `omegaHat_fibre`: `(K̂, F_w) = ε_w (2g − 2)`, with `g = dim H¹(X_K, O)` (repo degree theorem).
* `omegaSq_change`: `ω_ν² − ω̂² = −4g Σ_w ε_w E_w`, with `E_w = ∫ φ_w ∂∂̄φ_w/(πi) = (2/π)‖∂̄φ_w‖²`.
* `omegaSq_le`: `ω_ν² ≤ ω̂²`, so the extremum at `μ_can` is a MAXIMUM.
* `omegaSq_eq_iff` (`g ≥ 1`): equality iff `ν_w = μ_can,w` at every place.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.Noether ArithCoh.Faltings.CanonicalCartier
open scoped Topology Classical

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance extremalTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) := complexRationalPointTopology _ _
local instance extremalMeasurable (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) := borel _
local instance extremalBorel (w : InfinitePlace K) :
    BorelSpace (ComplexRationalPoint X.C₀ w.embedding) := ⟨rfl⟩

local notation "Fw" w => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (1 : ℝ)

/-- A family of area densities, one on each `X_w`. -/
abbrev ArchDensity := ∀ w : InfinitePlace K,
  ComplexFibreSmoothAreaDensity X.C₀ w.embedding X.smooth (SheafOfModules.unit X.C.X.ringCatSheaf)

/-- `φ_w` solves `∂∂̄φ_w/(πi) = ν_w − μ_can,w` at every place. -/
def ArchPoisson (A' : ArchDensity X) (φ : ArchTwist X) : Prop :=
  ∀ w : InfinitePlace K, DensityPoisson X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
    (faltingsCanonicalA X w) (A' w) (φ w)

/-- The metric twist of `ω` from `μ_can` to `ν`: `f_w = 2 φ_w − c_w`. -/
def omegaTwist (A' : ArchDensity X) (φ : ArchTwist X) : ArchTwist X := fun w =>
  (φ w + φ w) - complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth
    (talkConst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w) (A' w) (φ w))

/-- `ω_ν²`: the twisted self-pairing of `(K̂, f)`. -/
def omegaSq (A' : ArchDensity X) (φ : ArchTwist X) : ℝ :=
  twistPair X (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X)
    (omegaTwist X A' φ) (omegaTwist X A' φ)

/-- **The twist is the residue metric of `ν`** (M1): `‖·‖_{A'} = ‖·‖_can · e^{−f}`. -/
theorem omegaTwist_metric (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ)
    (w : InfinitePlace K) (p : ComplexRationalPoint X.C₀ w.embedding)
    (v : GeometricComplexPointFibre (complexLine X.C₀ w.embedding (omegaAdj X.C)) p.val) :
    (ArakelovOmegaMetric.residueMetric X.C w.embedding X.smooth (faltingsCanonicalP X w) (A' w)
        (X.connected w)).norm p v =
      (ArakelovOmegaMetric.residueMetric X.C w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsCanonicalA X w) (X.connected w)).norm p v *
        Real.exp (-((omegaTwist X A' φ w).val p).re) := by
  rw [residueNorm_change X.C w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
    (A' w) (X.connected w) (φ w) (hφ w) p v]
  congr 2
  change _ = -((φ w).val p + (φ w).val p - _).re
  simp only [Complex.sub_re, Complex.add_re]
  ring_nf
  rfl

/-- `(K̂, F_w) = ε_w (2g − 2)`. -/
theorem omegaHat_fibre (w : InfinitePlace K) :
    (canonPair X).pair (faltingsCanonicalOmegaHat X) (Fw w) =
      w.mult * (2 * (ArakelovOmegaMetric.genus X.C : ℝ) - 2) := by
  rw [ArakelovPairingSpec.actual_fibre_right, one_mul]
  congr 1
  rw [faltingsCanonicalOmegaHat_fst]
  unfold finiteGenericDegree Finsupp.sum
  exact actualRRCanonicalDegree_from_existingS3B X.C X.regular X.dim w.embedding X.smooth X.geomIrred
    (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)

variable (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  (hne : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint X.C₀ w.embedding))

/-- The Dirichlet energy `E_w(φ) = ∫ φ_w ∂∂̄φ_w/(πi)` at the place `w`. -/
abbrev placeEnergy (φ : ArchTwist X) (w : InfinitePlace K) : ℝ :=
  dirichletEnergy X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w) (φ w)

include hg hne in
theorem omegaTwist_mean (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ)
    (w : InfinitePlace K) : twistMean X (omegaTwist X A' φ) w = -placeEnergy X φ w := by
  haveI := hne w
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure X.C₀ w.embedding X.smooth _
    (faltingsCanonicalP X w) (faltingsCanonicalA X w)
  have hV := canonMeasure_real_univ X hg w
  have hi := complexFibreGlobalAreaMeasure_integrable X.C₀ w.embedding X.smooth _
    (faltingsCanonicalP X w) (faltingsCanonicalA X w) _
    (complexFibreSmoothScalar_continuous X.C₀ w.embedding X.smooth (φ w))
  simp only [placeEnergy]
  rw [dirichletEnergy_poisson X.C₀ w.embedding X.smooth _ _ (A' w) (φ w) (hφ w)]
  unfold twistMean omegaTwist talkConst
  change (∫ p, ((φ w).val p + (φ w).val p -
    (meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w) (φ w).val +
      meanAgainst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (A' w) (φ w).val))
    ∂canonMeasure X w).re = _
  have hii : Integrable (fun p => (φ w).val p + (φ w).val p) (canonMeasure X w) := hi.add hi
  rw [integral_sub hii (integrable_const _), integral_add hi hi, integral_const,
    Complex.real_smul]
  unfold meanAgainst
  change (_ - ((Measure.real (canonMeasure X w) univ : ℝ) : ℂ) * _).re = _
  rw [hV]
  simp only [inv_one, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.add_re]
  ring

theorem omegaTwist_energy (A' : ArchDensity X) (φ : ArchTwist X) (w : InfinitePlace K) :
    twistEnergy X (omegaTwist X A' φ) (omegaTwist X A' φ) w = 4 * placeEnergy X φ w := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure X.C₀ w.embedding X.smooth _
    (faltingsCanonicalP X w) (faltingsCanonicalA X w)
  have hL : complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (omegaTwist X A' φ w) = complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w) + complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w) := by
    unfold omegaTwist
    rw [complexFibreSmoothScalarFaltingsLaplacian_sub_constant,
      complexFibreSmoothScalarFaltingsLaplacian_add]
  have hint : ∀ f : ComplexRationalPoint X.C₀ w.embedding → ℂ, Continuous f →
      Integrable f (canonMeasure X w) := fun f hf =>
    complexFibreGlobalAreaMeasure_integrable X.C₀ w.embedding X.smooth _ _ _ f hf
  have hc := complexFibreSmoothScalar_continuous X.C₀ w.embedding X.smooth
  have h1 : Integrable (fun p => (φ w).val p * (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p) (canonMeasure X w) :=
    hint _ ((hc _).mul (hc _))
  have h2 : Integrable (fun p => (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p) (canonMeasure X w) := hint _ (hc _)
  unfold twistEnergy placeEnergy dirichletEnergy canonLF
  rw [hL]
  set c := talkConst X.C₀ w.embedding X.smooth (faltingsCanonicalP X w) (faltingsCanonicalA X w)
    (A' w) (φ w)
  have heq : (fun p => (omegaTwist X A' φ w).val p * (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w) + complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p) =
      fun p => 4 * ((φ w).val p * (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p) - (2 * c) * (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p := by
    funext p
    change ((φ w).val p + (φ w).val p - c) * ((complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p + (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (φ w)).val p) = _
    ring
  rw [heq, integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    complexFibreSmoothScalarFaltingsLaplacian_integral_zero, mul_zero, sub_zero]
  simp only [Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul, sub_zero]

include hg hne in
/-- **Change of `ω²`.** `ω_ν² − ω̂² = −4g Σ_w ε_w E_w`. -/
theorem omegaSq_change (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ) :
    omegaSq X A' φ - (canonPair X).pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) =
      -(4 * (ArakelovOmegaMetric.genus X.C : ℝ)) * ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w := by
  unfold omegaSq twistPair
  rw [Finset.mul_sum, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [omegaHat_fibre, omegaTwist_mean X hg hne A' φ hφ, omegaTwist_energy X A' φ]
  ring

include hg hne in
/-- **Extremality: a MAXIMUM.** `ω_ν² ≤ ω²_{μ_can}`. -/
theorem omegaSq_le (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ) :
    omegaSq X A' φ ≤ (canonPair X).pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) := by
  have h := omegaSq_change X hg hne A' φ hφ
  have hs : 0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (by positivity)
      (dirichletEnergy_nonneg _ _ _ _ _ _ (hφ w).real)
  have hg0 : 0 ≤ (ArakelovOmegaMetric.genus X.C : ℝ) := Nat.cast_nonneg _
  nlinarith

include hg hne in
/-- **Equality case** (`g ≥ 1`): `ω_ν² = ω²_{μ_can}` iff `ν_w = μ_can,w` at every place. -/
theorem omegaSq_eq_iff (hgen : 1 ≤ ArakelovOmegaMetric.genus X.C)
    (A' : ArchDensity X) (φ : ArchTwist X) (hφ : ArchPoisson X A' φ) :
    omegaSq X A' φ = (canonPair X).pair (faltingsCanonicalOmegaHat X) (faltingsCanonicalOmegaHat X) ↔
      ∀ (w : InfinitePlace K) (p : ComplexRationalPoint X.C₀ w.embedding),
        densityRatio X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p =
        Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth
          (SheafOfModules.unit X.C.X.ringCatSheaf) (faltingsCanonicalP X w) (A' w)) univ := by
  have h := omegaSq_change X hg hne A' φ hφ
  have hnn : ∀ w : InfinitePlace K, 0 ≤ (w.mult : ℝ) * placeEnergy X φ w := fun w =>
    mul_nonneg (by positivity) (dirichletEnergy_nonneg _ _ _ _ _ _ (hφ w).real)
  have hg4 : 0 < 4 * (ArakelovOmegaMetric.genus X.C : ℝ) := by
    have : (1 : ℝ) ≤ ArakelovOmegaMetric.genus X.C := by exact_mod_cast hgen
    linarith
  have hLφ : ∀ (w : InfinitePlace K) (p : ComplexRationalPoint X.C₀ w.embedding),
      (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth
      (faltingsCanonicalA X w) (φ w)).val p =
      (((densityRatio X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p /
        Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth _
          (faltingsCanonicalP X w) (A' w)) univ) - 1 : ℝ) : ℂ) := by
    intro w p
    haveI := hne w
    rw [(hφ w).eq p, show Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth _
      (faltingsCanonicalP X w) (faltingsCanonicalA X w)) univ = 1 from canonMeasure_real_univ X hg w,
      inv_one]
  constructor
  · intro heq w p
    have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * placeEnergy X φ w = 0 := by
      rw [heq, sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hg4.ne')
    have hw := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hnn w).mp hsum w (Finset.mem_univ _)
    have hE : placeEnergy X φ w = 0 :=
      (mul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr (InfinitePlace.mult_pos (w := w)).ne')
    obtain ⟨c, hc⟩ := (dirichletEnergy_eq_zero_iff _ _ _ _ _ (X.connected w) _ (hφ w).real).mp hE
    have h0 := hLφ w p
    rw [hc, complexFibreSmoothScalarFaltingsLaplacian_constant] at h0
    have h0' : (densityRatio X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p /
        Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth _
          (faltingsCanonicalP X w) (A' w)) univ) - 1 = 0 := by
      have : (((densityRatio X.C₀ w.embedding X.smooth (faltingsCanonicalA X w) (A' w) p /
        Measure.real (complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth _
          (faltingsCanonicalP X w) (A' w)) univ) - 1 : ℝ) : ℂ) = 0 := h0.symm
      exact_mod_cast this
    haveI := hne w
    obtain ⟨q⟩ := hne w
    have hV' := complexFibreGlobalAreaMeasure_real_univ_ne_zero X.C₀ w.embedding X.smooth _
      (faltingsCanonicalP X w) (A' w) q
    field_simp at h0'
    linarith
  · intro hr
    rw [sub_eq_zero.mp (h.trans ?_)]
    have : ∀ w : InfinitePlace K, placeEnergy X φ w = 0 := fun w => by
      unfold placeEnergy dirichletEnergy
      have hz : (fun p => (φ w).val p * (complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding
          X.smooth (faltingsCanonicalA X w) (φ w)).val p) = fun _ => 0 := by
        funext p
        obtain ⟨q⟩ := hne w
        have hV' := complexFibreGlobalAreaMeasure_real_univ_ne_zero X.C₀ w.embedding X.smooth _
          (faltingsCanonicalP X w) (A' w) q
        rw [hLφ w p, hr w p, div_self hV', sub_self, Complex.ofReal_zero, mul_zero]
      rw [hz, integral_zero, Complex.zero_re]
    simp [this]

end ArithCoh.FaltingsTalk
