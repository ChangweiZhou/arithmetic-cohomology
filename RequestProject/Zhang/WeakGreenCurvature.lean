import RequestProject.Archimedean.ComplexFibreNormalizedGreenPotential
import RequestProject.Zhang.Theorem21

/-!
# The weak Green equation on `X_σ` (reused from the branch) and the curvature of admissible metrics

The Deligne branch proves the weak Green equation for the normalized
logarithmic potential `g_q = complexFibreNormalizedLogPotential … q` of an
arbitrary smooth area density `A`:

  `complexFibreNormalizedLogPotential_faltings_weak_identity`
  (RequestProject/Archimedean/ComplexFibreNormalizedGreenPotential.lean):
  `∫ g_q · LF t dμ_A = t(q) − V⁻¹ ∫ t dμ_A` for every smooth `t`,

with `LF` the Faltings-normalized Laplacian and `V = μ_A(X_σ)`; i.e.
`dd^c g_q = δ_q − μ_A / V` weakly. (Its import closure carries the
branch's documented publication holds on four chart modules, but the theorem
has no hypotheses.) This closes the item "weak Green equation" left open in
Phases 1–3.

Here we sum it over a divisor on `X_σ`: for `D_σ = Σ_q n_q q`, the
logarithm of the admissible norm of the canonical section, `u = Σ_q n_q g_q`,
satisfies

  `∫ u · LF t dμ_A = Σ_q n_q t(q) − deg(D_σ) V⁻¹ ∫ t dμ_A`
  (`admissible_logNorm_weak_identity`),

which says `dd^c u = D_σ − deg(D_σ) μ_A / V`: the curvature of the
`A`-admissible metric on `O(D)` is `deg D · μ_A / V`. This is the identity
that makes `twistCurvature` (Theorem21.lean) the curvature of `e^{−f} h_A`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance weakGreenTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance weakGreenMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance weakGreenBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- `u = Σ_q n_q g_q`, minus the logarithm of the admissible norm of the
canonical section of `O(D_σ)`. -/
def admissibleLogNorm (n : ComplexRationalPoint C σ →₀ ℤ) (p : ComplexRationalPoint C σ) : ℂ :=
  n.sum fun q k => (k : ℂ) * complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p

/-- **The curvature of the admissible metric, weakly.** For every smooth `t`,
`∫ u · LF t dμ_A = Σ_q n_q t(q) − deg(D_σ) · V⁻¹ ∫ t dμ_A`, and the integrand
is integrable. -/
theorem admissible_logNorm_weak_identity (n : ComplexRationalPoint C σ →₀ ℤ)
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p => admissibleLogNorm C σ hSmooth P A hConnected n p *
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p)
      (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) ∧
    (∫ p, admissibleLogNorm C σ hSmooth P A hConnected n p *
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p
        ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) =
      (n.sum fun q k => (k : ℂ) * t.val q) -
        ((n.sum fun _ k => (k : ℂ)) *
          (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) *
          ∫ p, t.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth
            (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
  set μ := complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
  set LFt := (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val
  have hw := fun q => complexFibreNormalizedLogPotential_faltings_weak_identity C σ hSmooth P A
    hConnected q t
  have hexp : (fun p => admissibleLogNorm C σ hSmooth P A hConnected n p * LFt p) =
      fun p => ∑ q ∈ n.support, (n q : ℂ) *
        (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p * LFt p) := by
    funext p
    simp only [admissibleLogNorm, Finsupp.sum, Finset.sum_mul, mul_assoc]
  have hint : ∀ q ∈ n.support, Integrable (fun p => (n q : ℂ) *
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p * LFt p)) μ :=
    fun q _ => (hw q).1.const_mul _
  refine ⟨?_, ?_⟩
  · rw [hexp]; exact integrable_finset_sum _ hint
  · rw [hexp, integral_finset_sum _ hint]
    have hq : ∀ q, (∫ p, (n q : ℂ) *
        (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p * LFt p) ∂μ) =
        (n q : ℂ) * (t.val q - (((Measure.real μ univ)⁻¹ : ℝ) : ℂ) * ∫ p, t.val p ∂μ) := by
      intro q
      rw [integral_const_mul, (hw q).2]
    simp only [hq]
    unfold Finsupp.sum
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring

end ArithCoh.Zhang
