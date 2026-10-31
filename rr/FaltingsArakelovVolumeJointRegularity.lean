import FaltingsArakelovVolumeKernelFamily

/-! # Joint regularity of the Green function: the precise remaining lemma (M14 follow-up)

`ArakelovGreenJointRegularity` (rr/FaltingsArakelovVolumeKernelFamily.lean) is NOT proved. This
file records why the two suggested routes do not close with the HEAD tree, and names the single
analytic estimate that route (b) reduces to.

Route (a): reciprocity, separate continuity and harmonicity off the diagonal.
* `log G(p, ·) = -u_p` satisfies `Δ_F = V⁻¹`, not `0`, off `p`. Subtracting local chart solutions
  of `Δ_Euclid w = -2π A V⁻¹` gives functions that are harmonic in each variable separately.
* "Separately harmonic ⇒ jointly continuous" is Lelong's theorem (1945), not in Mathlib or here.
* The elementary mean-value proof needs a local bound on `g` that is uniform in BOTH variables.
  It also needs Fubini for the double average, which needs joint measurability of `g`. Neither is
  available, because the regular part `R_q` is chosen per pole by `Classical.choose`.

Route (b): a canonical parametrix and continuity in the pole.
* With a fixed partition, `Γ(x, y) = Σ_i χ_i(x) χ'_i(y) log |z_i(x) - z_i(y)|` is jointly continuous
  off the diagonal. `ρ(x, ·) = g(x, ·) - Γ(x, ·)` solves `Δ_F ρ(x, ·) = F(x, ·)` with `F` jointly
  continuous.
* Joint continuity of `ρ` then follows from the uniform `C⁰` a-priori estimate
  `ArakelovScalarC0Estimate` below, applied to `ρ(x, ·) - ρ(x', ·)`.
* The HEAD theory has only `L²` estimates (`𝒢` is bounded on `L²`) and qualitative smooth
  regularity. It has no Sobolev embedding and no quantitative `C⁰` bound.
* The spectral expansion does not converge pointwise without sup bounds on the eigenfunctions,
  which are also absent.

So the precise remaining analytic lemma is `ArakelovScalarC0Estimate`. Its proof (for example
`W^{2,p} ⊂ C⁰` in two dimensions, or a uniform-in-`q` `L¹` bound on `g(q, ·)`) is research-scale
relative to this tree. The reduction from it to `ArakelovGreenJointRegularity`, through the
canonical parametrix, is a further step and is not formalized here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovJointRegPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovJointRegPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- **Named Prop (NOT proved): uniform `C⁰` a-priori estimate for `Δ_F`.** There is a constant
`c` such that every smooth `t` with `∫ t dμ_A = 0` and `|Δ_F t| ≤ B` everywhere satisfies
`|t| ≤ c B` everywhere. -/
def ArakelovScalarC0Estimate : Prop :=
  ∃ c : ℝ, ∀ (t : complexFibreSmoothScalarSubmodule C σ hSmooth) (B : ℝ),
    (∫ q, t.val q ∂complexFibreGlobalAreaMeasure C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A) = 0 →
    (∀ q, ‖(complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val q‖ ≤ B) →
    ∀ q, ‖t.val q‖ ≤ c * B

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
