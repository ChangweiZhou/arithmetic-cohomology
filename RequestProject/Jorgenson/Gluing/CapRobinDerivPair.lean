module

public import RequestProject.Jorgenson.Gluing.CapRobinDeriv
public import RequestProject.Jorgenson.Gluing.ConvergenceDerivOps

/-!
# The `b`-component of the DtN comparison for the constructed cap Robin data

`traceNorm_deriv_R_sub_conjL_le` and `pairComparison_of_gap_of_split` with
`bₖ = capRobin hδₖ` (the Robin data of the constructed cap mode solutions, as functions of `μ`),
`s = (0, ∞)` and `D = max (capRobinConst δ₁) (capRobinConst δ₂)`: the differentiability,
positivity and derivative-bound hypotheses are discharged by `capRobin_hasDerivAt`,
`capRobin_nonneg`, `capRobin_deriv_le`; only the splitting `hX` (and, for the pair comparison,
the gap data and `ha`) remain.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence

namespace ArithCoh.Jorgenson.Gluing.CapRobinDeriv

/-- The three Robin hypotheses on `s = (0, ∞)`, for the constant `D ≥ capRobinConst δ`. -/
theorem capRobin_hyps {δ D : ℝ} (hδ : 0 < δ) (hD : capRobinConst δ ≤ D) :
    (∀ y ∈ Ioi (0 : ℝ), ∀ n, HasDerivAt (fun m => capRobin hδ m n) (capRobinDeriv hδ y n) y) ∧
    (∀ y ∈ Ioi (0 : ℝ), ∀ n, 0 ≤ capRobin hδ y n) ∧
    (∀ y ∈ Ioi (0 : ℝ), ∀ n,
      |capRobinDeriv hδ y n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) y) := by
  refine ⟨fun y hy n => capRobin_hasDerivAt hδ hy n, fun y _ n => capRobin_nonneg hδ y n,
    fun y hy n => ?_⟩
  have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
  exact (capRobin_deriv_le hδ hy0 n).trans (mul_le_mul_of_nonneg_right hD
    (Real.sqrt_nonneg _))

section BComponent

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **The `b`-component of the DtN comparison for the cap Robin data**:
`traceNorm_deriv_R_sub_conjL_le` with `bₖ = capRobin hδₖ`, keeping only the splitting `hX`. -/
theorem traceNorm_deriv_R_sub_conjL_le_capRobin (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H') {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {L T lam δ₁ δ₂ : ℝ} (hL : 8 ≤ L) (hT : 4 ≤ T) (hlam : 0 < lam)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hX : ∀ᶠ μ in 𝓝 lam, Ff.R μ - (2 * π) • annulusDtNOp (1 / 2) μ L =
      conjL (capFibreIso hp hq) (Fc.R μ - capInnerDtN T μ (capRobin hδ₁ μ) (capRobin hδ₂ μ))) :
    traceNorm (deriv Ff.R lam - conjL (capFibreIso hp hq) (deriv Fc.R lam)) ≤
      derivDecay L T (max (capRobinConst δ₁) (capRobinConst δ₂)) lam := by
  obtain ⟨h₁, h₁0, h₁'⟩ := capRobin_hyps hδ₁ (le_max_left (capRobinConst δ₁) (capRobinConst δ₂))
  obtain ⟨h₂, h₂0, h₂'⟩ := capRobin_hyps hδ₂ (le_max_right (capRobinConst δ₁) (capRobinConst δ₂))
  exact traceNorm_deriv_R_sub_conjL_le Ff Fc hp hq hL hT isOpen_Ioi (convex_Ioi 0) subset_rfl
    hlam h₁ h₂ h₁0 h₂0 h₁' h₂' hX

/-- **`PairComparison` for the cap Robin data**: `pairComparison_of_gap_of_split` with
`bₖ = capRobin hδₖ`, `D = max (capRobinConst δ₁) (capRobinConst δ₂)`, keeping `ha` and `hX`. -/
theorem pairComparison_of_gap_of_split_capRobin (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H')
    {cf δf cc δc K₀ : ℝ} (hcf : 0 < cf) (hδf : 0 < δf) (hcc : 0 < cc) (hδc : 0 < δc)
    (hclf : ∀ u, cf * ‖u‖ ^ 2 ≤ Ff.q u u + ‖Ff.ι u‖ ^ 2)
    (hgapf : ∀ u, δf * ‖Ff.ι u‖ ^ 2 ≤ Ff.q u u)
    (hclc : ∀ u, cc * ‖u‖ ^ 2 ≤ Fc.q u u + ‖Fc.ι u‖ ^ 2)
    (hgapc : ∀ u, δc * ‖Fc.ι u‖ ^ 2 ≤ Fc.q u u)
    (hKf : (1 + δf) * (‖Ff.γ‖ ^ 2 + 1) / (cf * δf) ≤ K₀)
    (hKc : (1 + δc) * (‖Fc.γ‖ ^ 2 + 1) / (cc * δc) ≤ K₀)
    (hP : IsHilbertSchmidt (Ff.P 1)) {lam : ℝ} (hlam0 : 0 < lam) {a : ℝ}
    {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (ha : ‖Ff.R lam - conjL (capFibreIso hp hq) (Fc.R lam)‖ ≤ a)
    {L T δ₁ δ₂ : ℝ} (hL : 8 ≤ L) (hT : 4 ≤ T) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hX : ∀ᶠ μ in 𝓝 lam, Ff.R μ - (2 * π) • annulusDtNOp (1 / 2) μ L =
      conjL (capFibreIso hp hq) (Fc.R μ - capInnerDtN T μ (capRobin hδ₁ μ) (capRobin hδ₂ μ))) :
    PairComparison Ff Fc lam hlam0 K₀ ((2 + 1 / δf) ^ 2 * hsNorm (Ff.P 1) ^ 2) a
      (derivDecay L T (max (capRobinConst δ₁) (capRobinConst δ₂)) lam) := by
  obtain ⟨h₁, h₁0, h₁'⟩ := capRobin_hyps hδ₁ (le_max_left (capRobinConst δ₁) (capRobinConst δ₂))
  obtain ⟨h₂, h₂0, h₂'⟩ := capRobin_hyps hδ₂ (le_max_right (capRobinConst δ₁) (capRobinConst δ₂))
  exact pairComparison_of_gap_of_split Ff Fc hcf hδf hcc hδc hclf hgapf hclc hgapc hKf hKc hP
    hlam0 hp hq ha hL hT isOpen_Ioi (convex_Ioi 0) subset_rfl hlam0 h₁ h₂ h₁0 h₂0 h₁' h₂' hX

end BComponent

end ArithCoh.Jorgenson.Gluing.CapRobinDeriv
