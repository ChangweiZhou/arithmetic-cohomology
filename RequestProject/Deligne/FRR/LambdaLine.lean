import RequestProject.Parshin.MetrizedLine

/-! # § Lambda (worker wF3), part B: a metrized line whose lattice is `I·(u)⁻¹` is a reframe

For `L : MetrizedFractionalLine K` with `L.lattice = I·(u)⁻¹`:
* `frrLambdaRescaledLine I hI m u`: lattice `I`, log-metric `m_w − log |u|_w`;
* **`frrLambda_line_eq_reframe`**: `L = (frrLambdaRescaledLine I hI L.logMetric u).reframe u hu`
  (an equality of metrized lines, `MetrizedFractionalLine.reframe` = change of generic coordinate by `u`);
* `frrLambda_degree_eq_rescaled`: the degrees agree (`reframe_degree`).
With `I = 𝔡(H⁰)` this is `λ(RΓ(ω̂)) = det H⁰` in the coordinate `det b₀ ⊗ g^∨` (part C).
-/

noncomputable section
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K]

section Line

open ArithCoh.Parshin

/-- The line with lattice `I` and log-metric `m − log |u|_w`. -/
def frrLambdaRescaledLine (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (m : InfinitePlace K → ℝ) (u : K) : MetrizedFractionalLine K where
  lattice := I
  lattice_ne_zero := hI
  logMetric w := m w - Real.log (w u)

theorem frrLambda_line_eq_reframe (L : MetrizedFractionalLine K) (I : FractionalIdeal (𝓞 K)⁰ K)
    (hI : I ≠ 0) {u : K} (hu : u ≠ 0)
    (h : L.lattice = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ u⁻¹) :
    L = (frrLambdaRescaledLine I hI L.logMetric u).reframe u hu := by
  obtain ⟨lat, hlat, m⟩ := L
  simp only at h
  subst h
  simp only [MetrizedFractionalLine.reframe, MetrizedFractionalLine.tensor,
    MetrizedFractionalLine.coordinateLine, frrLambdaRescaledLine, sub_add_cancel]

theorem frrLambda_degree_eq_rescaled (L : MetrizedFractionalLine K)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) {u : K} (hu : u ≠ 0)
    (h : L.lattice = I * FractionalIdeal.spanSingleton (𝓞 K)⁰ u⁻¹) :
    L.degree = (frrLambdaRescaledLine I hI L.logMetric u).degree := by
  conv_lhs => rw [frrLambda_line_eq_reframe L I hI hu h]
  exact MetrizedFractionalLine.reframe_degree _ _ _

end Line

end ArithCoh.Deligne.FRR
