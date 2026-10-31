module

public import RequestProject.Archimedean.ComplexFibreArakelovAreaDensityFinite

/-!
# M3 (G01): the canonical Arakelov area density `μ_Ar` on `X_σ`

For an L²-orthonormal basis `ω_1, …, ω_g` of the actual holomorphic one-forms
(`ComplexFibreUnitCorrectedHolomorphicOneForms`, with the intrinsic pairing
`⟨ω, ψ⟩ = Σ_k ∫ ρ_k conj(ω) ψ = ∫ (i/2) ψ ∧ conj ω`), the Arakelov form is
`μ_Ar = (i/2g) Σ_j ω_j ∧ conj ω_j`. In a chart coordinate `z = x + iy`,
`(i/2) dz ∧ dz̄ = dx ∧ dy`, so its coefficient against Lebesgue measure is
`(1/g) Σ_j |ω_j(z)|²`, which is `complexFibreBergmanDensityOfBasis`.

Proved here, with no `hpos` and no finite-dimensionality premise:
* the coefficient is independent of the orthonormal basis and of the partition;
* it is smooth on each chart target and transforms by `|dT/dz|²`;
* under base-point-freeness of the holomorphic forms it is strictly positive on
  every chart target, and it has total mass one on every finite partition when
  `X_σ` is nonempty (positivity of the genus is *derived* from base-point-freeness);
* hence it is a `ComplexFibreSmoothAreaDensity C σ hSmooth O`, the `A` input of
  `RR.riemannRoch`.

The single geometric input not proved here is
`ComplexFibreCanonicalBasePointFreeness`: for genus `g ≥ 1` the holomorphic
one-forms have no common zero. Classically this is Riemann–Roch on `X_σ`
(a common zero `p` gives `h⁰(O(p)) = 2`, hence a degree-one map to `ℙ¹`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "P₀" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance arakelovAreaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### The genus and the base-point-freeness obstruction -/

/-- The analytic genus of `X_σ`: the dimension of its holomorphic one-forms
(finite by `complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_ofTheta`). -/
def complexFibreAnalyticGenus : ℕ := Module.finrank ℂ Forms

/-- The holomorphic one-forms of `X_σ` have no common zero: at every point some
form has a nonzero coefficient in some chart at that point. -/
def ComplexFibreHolomorphicOneFormsBasePointFree : Prop :=
  ∀ p : ComplexRationalPoint C σ, ∃ w : Forms, ∃ i : I,
    p ∈ (φ i).source ∧ w.val i (φ i p) ≠ 0

/-- **The isolated obstruction (not proved here).** For genus `g ≥ 1` the
canonical system is base-point free. This is the classical consequence of
Riemann–Roch on the compact Riemann surface `X_σ`. -/
def ComplexFibreCanonicalBasePointFreeness : Prop :=
  0 < complexFibreAnalyticGenus C σ hSmooth →
    ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth

/-- Base-point-freeness in one chart at a point gives nonvanishing in every
chart containing it: the coefficients differ by a nonzero Jacobian. -/
theorem complexFibreHolomorphicOneFormsBasePointFree_chart
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth)
    (i : I) {z : ℂ} (hz : z ∈ (φ i).target) :
    ∃ w : Forms, w.val i z ≠ 0 := by
  obtain ⟨w, k, hk, hw⟩ := hbpf ((φ i).symm z)
  have hsrc : z ∈ ((φ i).symm.trans (φ k)).source := ⟨hz, hk⟩
  refine ⟨w, ?_⟩
  rw [w.property.2.1 i k z hsrc]
  exact mul_ne_zero hw (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O i k hsrc)

/-- Positivity of the genus is a consequence of base-point-freeness once
`X_σ` has a point; it is not a separate hypothesis. -/
theorem complexFibreAnalyticGenus_pos_of_basePointFree
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth)
    [Nonempty (ComplexRationalPoint C σ)] :
    0 < complexFibreAnalyticGenus C σ hSmooth := by
  obtain ⟨w, i, -, hw⟩ := hbpf (Classical.arbitrary _)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw rfl
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w, hw0⟩

/-- A positive genus forces a point of `X_σ` (a nonzero form has a chart). -/
theorem complexRationalPoint_nonempty_of_genus_pos
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) :
    Nonempty (ComplexRationalPoint C σ) := by
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hg
  by_contra hempty
  apply hw
  refine Subtype.ext (funext fun i => ?_)
  exact absurd ⟨i.center⟩ hempty

/-! ### The density -/

/-- The Arakelov coefficient `(1/g) Σ_j |ω_j|²` in the chart `i`, written with the
canonical unit partition and the standard orthonormal basis; both choices are
proved immaterial below. -/
def complexFibreArakelovAreaWeight (i : I) (z : ℂ) : ℝ :=
  complexFibreNonnegativeBergmanDensity C σ hSmooth P₀ i z

theorem complexFibreArakelovAreaWeight_eq_partition
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (i : I) (z : ℂ) :
    complexFibreArakelovAreaWeight C σ hSmooth i z =
      complexFibreNonnegativeBergmanDensity C σ hSmooth P i z :=
  complexFibreNonnegativeBergmanDensity_partition_independent C σ hSmooth P₀ P i z

/-- **The defining formula** `μ_Ar = (i/2g) Σ_j ω_j ∧ conj ω_j` for *any* finite
partition and *any* L²-orthonormal basis `(ω_j)` of the holomorphic forms. -/
theorem complexFibreArakelovAreaWeight_eq_basis
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P))
    (i : I) (z : ℂ) :
    complexFibreArakelovAreaWeight C σ hSmooth i z =
      (complexFibreAnalyticGenus C σ hSmooth : ℝ)⁻¹ *
        ∑ a : ι, Complex.normSq ((b a).val i z) := by
  rw [complexFibreArakelovAreaWeight_eq_partition C σ hSmooth P,
    complexFibreNonnegativeBergmanDensity_eq_basis C σ hSmooth P b i z]
  unfold complexFibreBergmanDensityOfBasis complexFibreAnalyticGenus
  rw [(complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).finrank_eq]

theorem complexFibreArakelovAreaWeight_nonneg (i : I) (z : ℂ) :
    0 ≤ complexFibreArakelovAreaWeight C σ hSmooth i z :=
  complexFibreNonnegativeBergmanDensity_nonneg C σ hSmooth P₀ i z

theorem complexFibreArakelovAreaWeight_zero_outside (i : I) (z : ℂ)
    (hz : z ∉ (φ i).target) :
    complexFibreArakelovAreaWeight C σ hSmooth i z = 0 :=
  complexFibreBergmanDensityOfBasis_zero_outside C σ hSmooth P₀
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀)) i z hz

theorem complexFibreArakelovAreaWeight_smooth (i : I) :
    ContDiffOn ℝ ∞ (complexFibreArakelovAreaWeight C σ hSmooth i) (φ i).target :=
  complexFibreNonnegativeBergmanDensity_smooth C σ hSmooth P₀ i

theorem complexFibreArakelovAreaWeight_transition
    (i j : I) {z : ℂ} (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    complexFibreArakelovAreaWeight C σ hSmooth i z =
      Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) *
        complexFibreArakelovAreaWeight C σ hSmooth j (((φ i).symm.trans (φ j)) z) :=
  complexFibreNonnegativeBergmanDensity_transition C σ hSmooth P₀ i j hz

/-- Strict positivity at a chart point is exactly nonvanishing of some actual
holomorphic form there. -/
theorem complexFibreArakelovAreaWeight_pos_iff
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth) (i : I) (z : ℂ) :
    0 < complexFibreArakelovAreaWeight C σ hSmooth i z ↔ ∃ w : Forms, w.val i z ≠ 0 := by
  have hP : 0 < Module.finrank ℂ
      (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀) := by
    rw [← (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P₀).finrank_eq]
    exact hg
  exact complexFibreBergmanDensityOfBasis_pos_iff C σ hSmooth P₀
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P₀)) hP i z

/-- **Strict positivity** of `μ_Ar` on every chart target, from base-point-freeness. -/
theorem complexFibreArakelovAreaWeight_pos
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth)
    (i : I) {z : ℂ} (hz : z ∈ (φ i).target) :
    0 < complexFibreArakelovAreaWeight C σ hSmooth i z := by
  haveI : Nonempty (ComplexRationalPoint C σ) := ⟨(φ i).symm z⟩
  exact (complexFibreArakelovAreaWeight_pos_iff C σ hSmooth
    (complexFibreAnalyticGenus_pos_of_basePointFree C σ hSmooth hbpf) i z).mpr
      (complexFibreHolomorphicOneFormsBasePointFree_chart C σ hSmooth hbpf i hz)

theorem complexFibreArakelovAreaWeight_supported_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (i : P.frames) :
    Integrable (fun z : ℂ => complexFibrePartitionChartWeight C σ hSmooth O P i z *
      complexFibreArakelovAreaWeight C σ hSmooth i.val z) := by
  simp_rw [complexFibreArakelovAreaWeight_eq_partition C σ hSmooth P]
  exact complexFibreBergmanDensityOfBasis_supported_integrable C σ hSmooth P
    (stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)) i

/-- Total mass one for a positive genus, on every finite partition. -/
theorem complexFibreArakelovAreaWeight_integral_one_of_genus_pos
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreArakelovAreaWeight C σ hSmooth i.val z) = 1 := by
  have hP : 0 < Module.finrank ℂ
      (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) := by
    rw [← (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).finrank_eq]
    exact hg
  simp_rw [complexFibreArakelovAreaWeight_eq_partition C σ hSmooth P]
  exact complexFibreNonnegativeBergmanDensity_integral_one C σ hSmooth P hP

/-- **Total mass one without `hpos`**: base-point-freeness and a point of `X_σ`
give positive genus, hence `∫ μ_Ar = 1` on every finite partition. -/
theorem complexFibreArakelovAreaWeight_integral_one
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth)
    [Nonempty (ComplexRationalPoint C σ)]
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        complexFibreArakelovAreaWeight C σ hSmooth i.val z) = 1 :=
  complexFibreArakelovAreaWeight_integral_one_of_genus_pos C σ hSmooth
    (complexFibreAnalyticGenus_pos_of_basePointFree C σ hSmooth hbpf) P

/-! ### The area-density package -/

/-- **`μ_Ar` as the area input `A` of `RR.riemannRoch`.** -/
def complexFibreArakelovAreaDensity
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth) :
    ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) where
  weight := complexFibreArakelovAreaWeight C σ hSmooth
  smooth := complexFibreArakelovAreaWeight_smooth C σ hSmooth
  positive := fun i _ hz => complexFibreArakelovAreaWeight_pos C σ hSmooth hbpf i hz
  transition := fun i j _ hz => complexFibreArakelovAreaWeight_transition C σ hSmooth i j hz

@[simp] theorem complexFibreArakelovAreaDensity_weight
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C σ hSmooth) :
    (complexFibreArakelovAreaDensity C σ hSmooth hbpf).weight =
      complexFibreArakelovAreaWeight C σ hSmooth := rfl

/-- The same package from `g ≥ 1` and the isolated base-point-freeness theorem. -/
def complexFibreArakelovAreaDensityOfGenusPos
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (hBPF : ComplexFibreCanonicalBasePointFreeness C σ hSmooth) :
    ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) :=
  complexFibreArakelovAreaDensity C σ hSmooth (hBPF hg)

/-- The packaged density is a probability density on every finite partition. -/
theorem complexFibreArakelovAreaDensityOfGenusPos_integral_one
    (hg : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (hBPF : ComplexFibreCanonicalBasePointFreeness C σ hSmooth)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    (∑ i : P.frames, ∫ z : ℂ,
      complexFibrePartitionChartWeight C σ hSmooth O P i z *
        (complexFibreArakelovAreaDensityOfGenusPos C σ hSmooth hg hBPF).weight i.val z) = 1 :=
  complexFibreArakelovAreaWeight_integral_one_of_genus_pos C σ hSmooth hg P

end ArithCoh.Archimedean
