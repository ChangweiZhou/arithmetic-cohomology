module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs
public import RequestProject.Archimedean.DeligneConstant_Lemma3
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bridge to frontier #4: Faltings metric-defect identification

Connects Theorem 7 to the DRR dependency-ledger entry
"Faltings-correction = c_g + shift identification" (currently `false`).

PROVED: the non-`log|det Y|` part of Theorem 7's RHS is homogeneous of
degree 1 in the degeneration parameters `s_e` — i.e. `δ` behaves like a
homogeneous degree-one (rational) function of the `log|t_e|`, NOT like a
rational *linear combination* of them (the naive hope refuted in the
paper's introduction, §1). The `−6·log|det Y|` term is the extra loglog
singularity. Consequence for the ledger: the Faltings metric-defect
identification cannot be discharged by naive `log|t_e|`-bookkeeping; it
must account for the graph Green's function and the period-matrix loglog
term.

Named: the fiberwise identification of the paper's `δ(C_s)` with our
`MetricRelations.delta` (both are "Faltings' δ"; the coincidence of the
two presentations is recorded, not proved). Open items are listed honestly
in `faltingsDefectOpenItems`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open ArithCoh.Archimedean.DeligneConstant

/-- Named identification: each smooth fiber carries `MetricRelations` data
whose `delta` is the paper's `δ(C_s)` (cf. `rel_F`: definition of Faltings'
delta). Recorded, not proved — but see `fiberDeltaBridge_of_relF` below:
the identification follows from the single checkable hypothesis that the
2021 `δ(C_s)` satisfies the `rel_F` metric relation on each fiber. -/
public structure FiberDeltaBridge {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp) where
  fiberData : (E → ℝ) → MetricRelations
  fiber_eq : ∀ s, (fiberData s).delta = d.deltaOf s

/-- The fiberwise identification is equivalent to the 2021 `δ(C_s)`
satisfying Faltings' defining metric relation `h_F = δ/4 + h_Θ` on each
fiber. PROVED: `rel_F` determines `delta` uniquely as `4·(hF − hTheta)`,
so the bridge reduces to this single checkable equation. -/
public def fiberDeltaBridge_of_relF {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp)
    (fiberData : (E → ℝ) → MetricRelations)
    (hrel : ∀ s, (fiberData s).hF = d.deltaOf s / 4 + (fiberData s).hTheta) :
    FiberDeltaBridge inp d := by
  refine ⟨fiberData, fun s => ?_⟩
  have hF := (fiberData s).rel_F
  have hs := hrel s
  linarith [hF, hs]

/-- Pure algebra backing `rhs_homogeneous`: after cancelling the loglog
terms, both sides are the same linear combination. -/
public theorem rhs_homog_step (L1 L2 GKK cG S1 S2 K A c : ℝ) :
    (-6 * L1 + c * GKK + A * (c * cG) + c * S1 + K * (c * S2) + 6 * L1)
      = c * ((-6 * L2 + GKK + A * cG + S1 + K * S2) + 6 * L2) := by
  ring

/-- The non-loglog part of Theorem 7's RHS is homogeneous of degree 1 in
`s` (§1). PROVED from the homogeneity of `g_Γ` (hence of `c(Γ)` and
`g_Γ(K,K)`). -/
public theorem rhs_homogeneous {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (c : ℝ) (hc : 0 < c) (s : E → ℝ) :
    thm7RHS inp gd d (fun e => c * s e) + 6 * d.logDetY (fun e => c * s e)
      = c * (thm7RHS inp gd d s + 6 * d.logDetY s) := by
  have h1 : ∑ e, c * s e = c * ∑ e, s e := by
    rw [Finset.mul_sum]
  have h2 : ∑ e, (inp.weight e)^2 * (c * s e)
      = c * ∑ e, (inp.weight e)^2 * s e := by
    have hpt : ∀ e ∈ (Finset.univ : Finset E),
        (inp.weight e)^2 * (c * s e) = c * ((inp.weight e)^2 * s e) := by
      intro e _
      ring
    rw [Finset.sum_congr rfl hpt, Finset.mul_sum]
  unfold thm7RHS
  simp only []
  rw [gKK_homog inp gd c hc s, cGamma_homog inp gd c hc s, h1, h2]
  ring

/-- The non-loglog part of Theorem 7's RHS: everything except the
`−6·log|det Y|` period term. -/
public def thm7GraphPart {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (gd : GraphGreenData inp)
    (s : E → ℝ) : ℝ :=
  gKK inp gd s
    + 4 * ((inp.genusTotal : ℝ) - 1) * cGamma inp gd s
    + ∑ e, s e
    + ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal) * ∑ e, (inp.weight e)^2 * s e

/-- Exact identification of the loglog period term with defect bookkeeping
(ledger item 3, corrected): the `−6·log|det Y|` term is EXACTLY IDENTIFIED,
not "absorbed into a bounded remainder" — a uniform bound on
`δ(C_s) − thm7GraphPart` is FALSE in general, since the loglog term grows
like `−log s` (unbounded below). What IS uniform is the defect after adding
the loglog term back: `δ(C_s) + 6·log|det Y|` exceeds the graph part by at
most a UNIFORM bounded amount below. PROVED from `Theorem7Data` alone. -/
public theorem loglog_identified_in_defect {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp gd d) :
    ∃ C, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s + 6 * d.logDetY s ≥ thm7GraphPart inp gd s - C := by
  obtain ⟨C, -, hC⟩ := t7.bound
  refine ⟨C, fun s hs => ?_⟩
  have habs := hC s hs
  rw [abs_le] at habs
  obtain ⟨hlo, -⟩ := habs
  have hdecomp : thm7RHS inp gd d s
      = -6 * d.logDetY s + thm7GraphPart inp gd s := by
    unfold thm7RHS thm7GraphPart
    ring
  linarith [hlo, hdecomp]

/-- Domination of the loglog term by the linear `s_e` terms: `δ(C_s)`
exceeds the graph part minus half the sum of the degeneration parameters,
up to a UNIFORM constant. PROVED from `loglog_identified_in_defect` plus
`LogLogDominated` (the paper's p.83 domination estimate). -/
public theorem loglog_dominated_by_linear {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp gd d) (lld : LogLogDominated inp d) :
    ∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s ≥ thm7GraphPart inp gd s - (1 / 2) * ∑ e, s e - C' := by
  obtain ⟨C, hC⟩ := loglog_identified_in_defect inp gd d t7
  obtain ⟨C4, h4⟩ := lld.bound
  refine ⟨C + C4, fun s hs => ?_⟩
  have hCs := hC s hs
  have h4s := h4 s hs
  linarith

/-- Status of the four ledger obligations, as precise mathematical statements.
Items 1 and 3 are discharged by the proved theorems above; items 2 and 4
name the exact missing analysis with pointers to the paper. -/
public theorem defectObligations_status {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp) :
    -- Obligation 1: fiberwise identification reduces to rel_F
    (∀ (fiberData : (E → ℝ) → MetricRelations),
      (∀ s, (fiberData s).hF = d.deltaOf s / 4 + (fiberData s).hTheta) →
      Nonempty (FiberDeltaBridge inp d))
    ∧ -- Obligation 3a: loglog term exactly identified — uniform in `s`,
      -- needs only Theorem7Data
    (∀ (gd : GraphGreenData inp) (_ : Theorem7Data inp gd d),
      ∃ C, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
        d.deltaOf s + 6 * d.logDetY s ≥ thm7GraphPart inp gd s - C)
    ∧ -- Obligation 3b: domination by the linear `s_e` terms — uniform in
      -- `s`, needs Theorem7Data + LogLogDominated
    (∀ (gd : GraphGreenData inp) (_ : Theorem7Data inp gd d)
      (_ : LogLogDominated inp d),
      ∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
        d.deltaOf s ≥ thm7GraphPart inp gd s - (1 / 2) * ∑ e, s e - C') := by
  refine ⟨?_, ?_, ?_⟩
  · intro fiberData hrel
    exact ⟨fiberDeltaBridge_of_relF inp d fiberData hrel⟩
  · intro gd t7
    exact loglog_identified_in_defect inp gd d t7
  · intro gd t7 lld
    exact loglog_dominated_by_linear inp gd d t7 lld

/-- Honest ledger of what remains open for frontier #4 after this paper's
contribution. Items 1 and 3 now have proved conditional dischargers
(`fiberDeltaBridge_of_relF`, `loglog_identified_in_defect`,
`loglog_dominated_by_linear`, `defectObligations_status`); items 2 and 4
name the precise missing analysis. -/
public def faltingsDefectOpenItems : List String :=
  [ "Fiberwise identification of the paper's δ(C_s) with MetricRelations.delta: REDUCED to verifying rel_F on each fiber (fiberDeltaBridge_of_relF)"
  , "Exact Faltings-correction = c_g + shift identification in degenerating families: needs FaltingsMetricComparison (Arakelov↔Faltings metric comparison, not in the 2021 paper)"
  , "The −6log|det Y| period term: EXACTLY IDENTIFIED, not absorbed — a uniform bound on δ − graphPart is FALSE (the loglog term grows like −log s, unbounded below). What IS uniform: (i) the defect after adding back 6·logDetY, via loglog_identified_in_defect (needs only Theorem7Data); (ii) domination by the linear s_e terms, via loglog_dominated_by_linear (needs + LogLogDominated)"
  , "Discharging the named analytic inputs: Theorem7Data (§6 asymptotic analysis), Lemma6Data (Zhang [9] metrized-graph analysis), LogLogDominated (period-matrix loglog estimate p.83), GraphGreenData (§5 Green function construction)"
  ]

end ArithCoh.Faltings.Degenerating
