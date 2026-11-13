module

public import RequestProject.Archimedean.ComplexFibreIntrinsicHolomorphicFormPairing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The normalized nonnegative Bergman density of actual holomorphic forms

Finite-dimensionality is explicit here until the actual complementary-section
finite-dimensional theorem is transported through the constructed unit
correction. No base-point-freeness hypothesis is used. The density may vanish
at a point. Positive finrank is used only for the normalization to total mass
one; strict pointwise positivity is a separate geometric issue.

This file is a source-only candidate until its exact project and Mathlib
dependencies and this owner pass the serial checked gate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace ComplexConjugate ContDiff

namespace ArithCoh.Archimedean

/-- Finite unitary Parseval for an arbitrary linear functional. The explicit
finite representer avoids an additional Riesz or completeness construction. -/
theorem complexLinearFunctional_orthonormalBasis_energy_independent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) (c : OrthonormalBasis κ ℂ E)
    (f : E →ₗ[ℂ] ℂ) :
    (∑ a : ι, Complex.normSq (f (b a))) =
      ∑ a : κ, Complex.normSq (f (c a)) := by
  classical
  let v : E := ∑ a : ι, conj (f (b a)) • b a
  have hf (x : E) : ⟪v, x⟫_ℂ = f x := by
    calc
      _ = ∑ a : ι, f (b a) * ⟪b a, x⟫_ℂ := by
        simp [v, sum_inner, inner_smul_left, mul_comm]
      _ = f (∑ a : ι, ⟪b a, x⟫_ℂ • b a) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_smul]
        exact mul_comm _ _
      _ = f x := congrArg f (b.sum_repr' x)
  calc
    _ = ∑ a : ι, ‖⟪v, b a⟫_ℂ‖ ^ 2 := by
      simp only [hf, Complex.normSq_eq_norm_sq]
    _ = ‖v‖ ^ 2 := b.sum_sq_norm_inner_left v
    _ = ∑ a : κ, ‖⟪v, c a⟫_ℂ‖ ^ 2 := (c.sum_sq_norm_inner_left v).symm
    _ = _ := by simp only [hf, Complex.normSq_eq_norm_sq]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance nonnegativeBergmanPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

local notation "E" => ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P

/-- Evaluation reads the actual original differential coefficient. -/
def complexFibreHolomorphicOneFormEvaluation (i : I) (z : ℂ) :
    ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P →ₗ[ℂ] ℂ :=
  { toFun := fun s => s.val i z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite Bergman sum divided by the dimension of the actual form space.
This definition itself does not assert positive dimension or no common zeros. -/
def complexFibreBergmanDensityOfBasis (b : OrthonormalBasis ι ℂ E)
    (i : I) (z : ℂ) : ℝ :=
  (Module.finrank ℂ E : ℝ)⁻¹ * ∑ a : ι, Complex.normSq ((b a).val i z)

theorem complexFibreBergmanDensityOfBasis_nonneg (b : OrthonormalBasis ι ℂ E)
    (i : I) (z : ℂ) :
    0 ≤ complexFibreBergmanDensityOfBasis C σ hSmooth P b i z := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _

theorem complexFibreBergmanDensityOfBasis_zero_outside (b : OrthonormalBasis ι ℂ E)
    (i : I) (z : ℂ) (hz : z ∉ (φ i).target) :
    complexFibreBergmanDensityOfBasis C σ hSmooth P b i z = 0 := by
  unfold complexFibreBergmanDensityOfBasis
  simp only [fun a => (b a).property.2.2 i z hz, Complex.normSq_zero, Finset.sum_const_zero, mul_zero]

/-- The basis-independent quantity is proved by finite Parseval applied to
the actual coefficient evaluation map. -/
theorem complexFibreBergmanDensityOfBasis_basis_independent
    (b : OrthonormalBasis ι ℂ E) (c : OrthonormalBasis κ ℂ E) (i : I) (z : ℂ) :
    complexFibreBergmanDensityOfBasis C σ hSmooth P b i z =
      complexFibreBergmanDensityOfBasis C σ hSmooth P c i z := by
  unfold complexFibreBergmanDensityOfBasis
  congr 1
  exact complexLinearFunctional_orthonormalBasis_energy_independent b c
    (complexFibreHolomorphicOneFormEvaluation C σ hSmooth P i z)

/-- Strict positivity is equivalent to nonvanishing of some actual form at
the point. This identifies the missing no-common-zero assertion without
assuming it in the definition or any preceding nonnegative-density theorem. -/
theorem complexFibreBergmanDensityOfBasis_pos_iff (b : OrthonormalBasis ι ℂ E)
    (hpos : 0 < Module.finrank ℂ E) (i : I) (z : ℂ) :
    0 < complexFibreBergmanDensityOfBasis C σ hSmooth P b i z ↔
      ∃ form : E, form.val i z ≠ 0 := by
  classical
  have hr : 0 < (Module.finrank ℂ E : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hpos)
  unfold complexFibreBergmanDensityOfBasis
  rw [mul_pos_iff_of_pos_left hr,
    Finset.sum_pos_iff_of_nonneg (fun a _ => Complex.normSq_nonneg ((b a).val i z))]
  simp only [Finset.mem_univ, true_and, Complex.normSq_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨b a, ha⟩
  · rintro ⟨form, hform⟩
    by_contra h
    have hz : ∀ a : ι, (b a).val i z = 0 := by simpa only [not_exists, not_not] using h
    let f := complexFibreHolomorphicOneFormEvaluation C σ hSmooth P i z
    have hfzero (a : ι) : f (b a) = 0 := hz a
    have hzero : f form = 0 := by
      rw [← b.sum_repr' form, map_sum]
      simp only [map_smul, hfzero, smul_zero, Finset.sum_const_zero]
    exact hform hzero

/-- The original differential transition contributes precisely the actual
norm-square coordinate Jacobian to the nonnegative density. -/
theorem complexFibreBergmanDensityOfBasis_transition (b : OrthonormalBasis ι ℂ E)
    (i j : I) {z : ℂ} (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    complexFibreBergmanDensityOfBasis C σ hSmooth P b i z =
      Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) *
        complexFibreBergmanDensityOfBasis C σ hSmooth P b j (((φ i).symm.trans (φ j)) z) := by
  unfold complexFibreBergmanDensityOfBasis
  simp_rw [fun a => (b a).property.2.1 i j z hz, Complex.normSq_mul]
  rw [← Finset.sum_mul]
  ring

/-- Smoothness is local on the actual chart targets, as it should be for
a differential density with zero extension outside each chart. -/
theorem complexFibreBergmanDensityOfBasis_smooth (b : OrthonormalBasis ι ℂ E) (i : I) :
    ContDiffOn ℝ ∞ (complexFibreBergmanDensityOfBasis C σ hSmooth P b i) (φ i).target := by
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro a _
  have ha := ((b a).property.1 i).contDiffOn_of_completeSpace (n := ∞)
  have h := ha.restrict_scalars ℝ
  have hre := Complex.reCLM.contDiff.comp_contDiffOn h
  have him := Complex.imCLM.contDiff.comp_contDiffOn h
  simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)

/-- The real nonnegative diagonal of the original supported pairing. -/
theorem complexFibreSupportedHolomorphicOneFormPairingDensity_self
    (form : E) (i : P.frames) (z : ℂ) :
    complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P form form i z =
      ((complexFibrePartitionChartWeight C σ hSmooth O P i z *
        Complex.normSq (form.val i.val z) : ℝ) : ℂ) := by
  unfold complexFibreSupportedHolomorphicOneFormPairingDensity
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

theorem complexFibreHolomorphicOneFormDiagonal_integrable (form : E) (i : P.frames) :
    Integrable (fun z : ℂ => complexFibrePartitionChartWeight C σ hSmooth O P i z *
      Complex.normSq (form.val i.val z)) := by
  have h := (complexFibreSupportedHolomorphicOneFormPairingDensity_integrable
    C σ hSmooth P form form i).re
  apply h.congr
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [complexFibreSupportedHolomorphicOneFormPairingDensity_self]
    rfl

theorem complexFibreHolomorphicOneFormDiagonal_integral (form : E) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z * Complex.normSq (form.val i.val z)) =
      (complexFibreHolomorphicOneFormPairing C σ hSmooth P form form).re := by
  have h : complexFibreHolomorphicOneFormPairing C σ hSmooth P form form =
      ((∑ i : P.frames, ∫ z : ℂ,
        complexFibrePartitionChartWeight C σ hSmooth O P i z *
          Complex.normSq (form.val i.val z) : ℝ) : ℂ) := by
    unfold complexFibreHolomorphicOneFormPairing
    simp_rw [complexFibreSupportedHolomorphicOneFormPairingDensity_self, integral_complex_ofReal]
    exact (Complex.ofReal_sum _ _).symm
  exact (congrArg Complex.re h).symm

theorem complexFibreBergmanDensityOfBasis_supported_integrable
    (b : OrthonormalBasis ι ℂ E) (i : P.frames) :
    Integrable (fun z : ℂ =>
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreBergmanDensityOfBasis C σ hSmooth P b i.val z) := by
  have h := (integrable_finset_sum Finset.univ (fun a _ =>
    complexFibreHolomorphicOneFormDiagonal_integrable C σ hSmooth P (b a) i)).const_mul
      ((Module.finrank ℂ E : ℝ)⁻¹)
  apply h.congr
  exact Filter.Eventually.of_forall fun z => by
    simp only [complexFibreBergmanDensityOfBasis, ← Finset.mul_sum]
    ring

/-- The displayed normalization is proved by the literal partition integral
and orthonormality. Positive finrank is the sole nonvanishing premise. -/
theorem complexFibreBergmanDensityOfBasis_integral_one (b : OrthonormalBasis ι ℂ E)
    (hpos : 0 < Module.finrank ℂ E) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreBergmanDensityOfBasis C σ hSmooth P b i.val z) = 1 := by
  classical
  let r : ℝ := (Module.finrank ℂ E : ℝ)⁻¹
  let F := fun (a : ι) (i : P.frames) (z : ℂ) =>
    complexFibrePartitionChartWeight C σ hSmooth O P i z * Complex.normSq ((b a).val i.val z)
  have hint (a : ι) (i : P.frames) : Integrable (F a i) :=
    complexFibreHolomorphicOneFormDiagonal_integrable C σ hSmooth P (b a) i
  have henergy (a : ι) : (∑ i : P.frames, ∫ z : ℂ, F a i z) = 1 := by
    rw [complexFibreHolomorphicOneFormDiagonal_integral C σ hSmooth P (b a),
      ← complexFibreHolomorphicOneFormEnergySection_inner, b.inner_eq_one]
    rfl
  have hchart (i : P.frames) :
      (∫ z : ℂ, complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreBergmanDensityOfBasis C σ hSmooth P b i.val z) =
      r * ∑ a : ι, ∫ z : ℂ, F a i z := by
    calc
      _ = ∫ z : ℂ, r * ∑ a : ι, F a i z := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [complexFibreBergmanDensityOfBasis, r, F, ← Finset.mul_sum]
          ring
      _ = r * ∫ z : ℂ, ∑ a : ι, F a i z := integral_const_mul _ _
      _ = _ := congrArg (fun t : ℝ => r * t)
        (integral_finset_sum _ (fun a _ => hint a i))
  calc
    _ = ∑ i : P.frames, r * ∑ a : ι, ∫ z : ℂ, F a i z :=
      Finset.sum_congr rfl (fun i _ => hchart i)
    _ = r * ∑ a : ι, ∑ i : P.frames, ∫ z : ℂ, F a i z := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = r * ∑ _a : ι, (1 : ℝ) := by simp_rw [henergy]
    _ = 1 := by
      have hcard : Fintype.card ι = Module.finrank ℂ E :=
        (Module.finrank_eq_card_basis b.toBasis).symm
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard, r]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))

variable [FiniteDimensional ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)]

/-- A fixed choice of orthonormal basis defines the normalized nonnegative
density; the preceding theorem proves that its value is choice-independent. -/
def complexFibreNonnegativeBergmanDensity (i : I) (z : ℂ) : ℝ :=
  complexFibreBergmanDensityOfBasis C σ hSmooth P (stdOrthonormalBasis ℂ E) i z

theorem complexFibreNonnegativeBergmanDensity_eq_basis (b : OrthonormalBasis ι ℂ E)
    (i : I) (z : ℂ) :
    complexFibreNonnegativeBergmanDensity C σ hSmooth P i z =
      complexFibreBergmanDensityOfBasis C σ hSmooth P b i z :=
  complexFibreBergmanDensityOfBasis_basis_independent C σ hSmooth P
    (stdOrthonormalBasis ℂ E) b i z

theorem complexFibreNonnegativeBergmanDensity_nonneg (i : I) (z : ℂ) :
    0 ≤ complexFibreNonnegativeBergmanDensity C σ hSmooth P i z :=
  complexFibreBergmanDensityOfBasis_nonneg C σ hSmooth P (stdOrthonormalBasis ℂ E) i z

theorem complexFibreNonnegativeBergmanDensity_transition
    (i j : I) {z : ℂ} (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    complexFibreNonnegativeBergmanDensity C σ hSmooth P i z =
      Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) *
        complexFibreNonnegativeBergmanDensity C σ hSmooth P j (((φ i).symm.trans (φ j)) z) :=
  complexFibreBergmanDensityOfBasis_transition C σ hSmooth P (stdOrthonormalBasis ℂ E) i j hz

theorem complexFibreNonnegativeBergmanDensity_smooth (i : I) :
    ContDiffOn ℝ ∞ (complexFibreNonnegativeBergmanDensity C σ hSmooth P i) (φ i).target :=
  complexFibreBergmanDensityOfBasis_smooth C σ hSmooth P (stdOrthonormalBasis ℂ E) i

theorem complexFibreNonnegativeBergmanDensity_integral_one
    (hpos : 0 < Module.finrank ℂ E) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreNonnegativeBergmanDensity C σ hSmooth P i.val z) = 1 :=
  complexFibreBergmanDensityOfBasis_integral_one C σ hSmooth P (stdOrthonormalBasis ℂ E) hpos

end ArithCoh.Archimedean
