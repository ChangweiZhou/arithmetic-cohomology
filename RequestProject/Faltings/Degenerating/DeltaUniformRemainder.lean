module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Lemma2
public import RequestProject.Faltings.Degenerating.DefectBridge
public import RequestProject.Faltings.Degenerating.GraphLaplacianGreen

/-!
# The uniform remainder estimate, factored (Faltings 2021, §§2–6)

`Theorem7Data` — the uniform bound `|δ(C_s) − thm7RHS| ≤ C` for
`min_e s_e ≥ 2` — is the paper's analytic core and the "genuinely uniform
remainder estimate" the 2021 chain needs. We factor it into:

* the ANALYTIC input: `MidpointAsymptoticsData`, the uniform bound in the
  paper's p.82 *midpoint form* `|δ(C_s) − midpointRHS| ≤ C₁`. This is what
  §§2–6 actually prove: admissible metrics on the degenerating family
  (§§2–4), the §5 Green-function interpolation analysis (whose proved
  ingredients are `faltings_lemma2`, `faltings_corollary3`,
  `integral_interpCorrection`, `lemma4_correction_bound`,
  `prop5Correction_nonneg` in `HarmonicEstimates_*`), and the §6
  period-matrix asymptotics; and
* the PROVED algebraic repackaging: `midpoint_eq_thm7RHS`
  (`DeltaAsymptotics_Lemma2`: Lemma 3 + the p.83 midpoint identities).

`theorem7_of_midpoint` derives `Theorem7Data` from these two by the triangle
inequality. The genuinely missing analysis is thus isolated as exactly the
midpoint-form uniform estimate.

Combined with `GraphGreenData.ofLaplacian` (the graph Green function is now
*constructed* by linear algebra), `degeneration_master` states the 2021
chain's exact remaining named inputs: `GreenKernelHyp` (connectedness),
`MidpointAsymptoticsData` (§§2–6), `lemma3_repackaging` + `Lemma6Data`
(Zhang [9] metrized-graph analysis), and `LogLogDominated` (p.83
period-matrix estimate).
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- The §§2–6 analytic core in midpoint form (Faltings 2021, pp. 82–83):
`δ(C_s)` is uniformly close to the p.82 midpoint expression for
`min_e s_e ≥ 2`. This packages: admissible metrics on the degenerating
family (§§2–4), the §5 Green-function interpolation analysis, and the §6
period-matrix asymptotics. NAMED — the deep analysis. -/
public structure MidpointAsymptoticsData {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp) where
  bound : ∃ C, 0 ≤ C ∧ ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
    |d.deltaOf s - midpointRHS inp gd d s| ≤ C

/-- PROVED: the midpoint uniform estimate plus the Lemma 3 repackaging
give Theorem 7's uniform estimate, by the triangle inequality
(`midpoint_eq_thm7RHS` identifies the two right-hand sides). -/
public theorem theorem7_of_midpoint {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (hma : MidpointAsymptoticsData inp gd d)
    (h3 : lemma3_repackaging inp gd) :
    Theorem7Data inp gd d := by
  obtain ⟨C, hC0, hC⟩ := hma.bound
  refine ⟨C, hC0, fun s hs => ?_⟩
  have hmid := midpoint_eq_thm7RHS inp gd d h3 s
  rw [← hmid]
  exact hC s hs

/-- Master dependency statement for the 2021 chain after this module's
contribution. The graph Green data is now *constructed*
(`GraphGreenData.ofLaplacian`); the DefectBridge conclusions
(loglog identification, linear domination) rest on exactly the named
inputs listed. PROVED. -/
public theorem degeneration_master {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp)
    (hker : GreenKernelHyp inp)
    (hma : MidpointAsymptoticsData inp (GraphGreenData.ofLaplacian inp hker) d)
    (h3 : lemma3_repackaging inp (GraphGreenData.ofLaplacian inp hker))
    (l6 : Lemma6Data inp (GraphGreenData.ofLaplacian inp hker))
    (lld : LogLogDominated inp d) :
    -- (a) Theorem 7's uniform remainder estimate, from the midpoint analysis
    (∃ C, 0 ≤ C ∧ ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      |d.deltaOf s
        - thm7RHS inp (GraphGreenData.ofLaplacian inp hker) d s| ≤ C)
    ∧ -- (b) loglog exactly identified: uniform defect after adding back 6·logDetY
    (∃ C, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s + 6 * d.logDetY s
        ≥ thm7GraphPart inp (GraphGreenData.ofLaplacian inp hker) s - C)
    ∧ -- (c) loglog dominated by the linear s_e terms
    (∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s ≥ thm7GraphPart inp (GraphGreenData.ofLaplacian inp hker) s
        - (1 / 2) * ∑ e, s e - C') := by
  have t7 : Theorem7Data inp (GraphGreenData.ofLaplacian inp hker) d :=
    theorem7_of_midpoint inp _ d hma h3
  obtain ⟨C, hC0, hC⟩ := t7.bound
  refine ⟨⟨C, hC0, hC⟩, ?_, ?_⟩
  · exact loglog_identified_in_defect inp _ d t7
  · exact loglog_dominated_by_linear inp _ d t7 lld

/-- Refined honest ledger of the 2021 analytic inputs after this module.
`GraphGreenData` itself is now CONSTRUCTED (finite-dimensional linear
algebra: `GraphGreenData.ofLaplacian`); the paper's minimum-principle
consequence `g_Γ(A,A) ≤ 0` is proved. What remains is exactly: -/
public def greenAnalyticLedger : List String :=
  [ "GreenKernelHyp: kernel of the incidence matrix = constants (dual-graph connectedness; graph-theoretic, not analytic)"
  , "MidpointAsymptoticsData: uniform |δ(C_s) − midpointRHS| ≤ C for min_e s_e ≥ 2 — the §§2–6 analytic core (admissible metrics degenerating through the nodes, §5 Green-function interpolation, §6 period-matrix asymptotics)"
  , "lemma3_repackaging: Lemma 3 vertex-term repackaging (metrized-graph theory)"
  , "Lemma6Data: Lemma 6 shift g_Γ(K,A) = g_Γ(A,A) − c(Γ) and the g_Γ(K,K) estimate (Zhang [9, Theorem 3.2], metrized-graph analysis)"
  , "LogLogDominated: the −6·log|det Y| loglog term dominated by the s_e terms (paper p.83 period-matrix estimate)"
  ]

end ArithCoh.Faltings.Degenerating
