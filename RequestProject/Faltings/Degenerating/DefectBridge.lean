import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs
import RequestProject.Archimedean.DeligneConstant_Lemma3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge to frontier #4: Faltings metric-defect identification

Connects Theorem 7 to the DRR dependency-ledger entry
"Faltings-correction = c_g + shift identification" (currently `false`).

PROVED: the non-`log|det Y|` part of Theorem 7's RHS is homogeneous of
degree 1 in the degeneration parameters `s_e` — i.e. `δ` behaves like a
homogeneous degree-one (rational) function of the `log|t_e|`, NOT like a
rational *linear combination* of them (the naive hope refuted in the
paper's introduction, §1). The `−6·log|det Y|` term is the extra loglog
singularity.  The graph part is now constructed (`Graph.GenusGraph.rhs7`),
so homogeneity is a theorem about the actual graph, not about named data.

Named: the fiberwise identification of the paper's `δ(C_s)` with our
`MetricRelations.delta`. Open items are listed in `faltingsDefectOpenItems`.
-/

noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open ArithCoh.Archimedean.DeligneConstant
open ArithCoh.Faltings.Degenerating.Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Named identification: each smooth fiber carries `MetricRelations` data
whose `delta` is the paper's `δ(C_s)`. -/
structure FiberDeltaBridge (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) where
  fiberData : (E → ℝ) → MetricRelations
  fiber_eq : ∀ s, (fiberData s).delta = d.deltaOf s

/-- The fiberwise identification reduces to the single checkable equation
`h_F = δ/4 + h_Θ` on each fiber. -/
def fiberDeltaBridge_of_relF (inp : DegenerationInput V E) (d : FaltingsDeltaData inp)
    (fiberData : (E → ℝ) → MetricRelations)
    (hrel : ∀ s, (fiberData s).hF = d.deltaOf s / 4 + (fiberData s).hTheta) :
    FiberDeltaBridge inp d := by
  refine ⟨fiberData, fun s => ?_⟩
  have hF := (fiberData s).rel_F
  have hs := hrel s
  linarith [hF, hs]

/-- Pure algebra backing `rhs_homogeneous`. -/
theorem rhs_homog_step (L1 L2 G c : ℝ) :
    (-6 * L1 + c * G + 6 * L1) = c * ((-6 * L2 + G) + 6 * L2) := by
  ring

/-- The non-loglog part of Theorem 7's RHS is homogeneous of degree 1 in `s`. PROVED. -/
theorem rhs_homogeneous (inp : DegenerationInput V E) (d : FaltingsDeltaData inp)
    {s : E → ℝ} (hs : ∀ e, 0 < s e) (c : ℝ) (hc : 0 < c) :
    thm7RHS inp d (fun e => c * s e) + 6 * d.logDetY (fun e => c * s e)
      = c * (thm7RHS inp d s + 6 * d.logDetY s) := by
  simp only [thm7RHS, GenusGraph.rhs7_scale hs (genus_pos inp) hc]
  ring

/-- The non-loglog part of Theorem 7's RHS (the constructed graph part). -/
def thm7GraphPart (inp : DegenerationInput V E) (s : E → ℝ) : ℝ := inp.graph.rhs7 s

/-- The `−6·log|det Y|` term is exactly identified: `δ + 6·log|det Y|` exceeds the
graph part by at most a uniform constant below. PROVED from `Theorem7Data`. -/
theorem loglog_identified_in_defect (inp : DegenerationInput V E) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp d) :
    ∃ C, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s + 6 * d.logDetY s ≥ thm7GraphPart inp s - C := by
  obtain ⟨C, -, hC⟩ := t7.bound
  refine ⟨C, fun s hs => ?_⟩
  have hlo := (abs_le.mp (hC s hs)).1
  simp only [thm7RHS, thm7GraphPart] at hlo ⊢
  linarith

/-- Domination of the loglog term by the linear `s_e` terms. PROVED from
`loglog_identified_in_defect` plus `LogLogDominated`. -/
theorem loglog_dominated_by_linear (inp : DegenerationInput V E) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp d) (lld : LogLogDominated inp d) :
    ∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s ≥ thm7GraphPart inp s - (1 / 2) * ∑ e, s e - C' := by
  obtain ⟨C, hC⟩ := loglog_identified_in_defect inp d t7
  obtain ⟨C4, h4⟩ := lld.bound
  refine ⟨C + C4, fun s hs => ?_⟩
  have hCs := hC s hs
  have h4s := h4 s hs
  linarith

/-- With Lemma 6's hypothesis `K ≥ 0` (semistable dual graph), Theorem 7 and
`LogLogDominated` give `δ ≥ 4g(g−1)c(Γ)/(2g−1) + (g−1)/(3g)Σw²s + ½Σs − C`. -/
theorem delta_lower_bound (inp : DegenerationInput V E) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp d) (lld : LogLogDominated inp d)
    (hK : ∀ v, 0 ≤ canonDiv inp v) :
    ∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
      d.deltaOf s ≥ 4 * inp.graph.genusTotal * ((inp.graph.genusTotal : ℝ) - 1) *
        cGamma inp s / (2 * inp.graph.genusTotal - 1) +
        ((inp.graph.genusTotal : ℝ) - 1) / (3 * inp.graph.genusTotal) *
          ∑ e, weight inp s e ^ 2 * s e + (1 / 2) * ∑ e, s e - C' := by
  obtain ⟨C', hC'⟩ := loglog_dominated_by_linear inp d t7 lld
  refine ⟨C', fun s hs => ?_⟩
  have hs' : ∀ e, 0 < s e := fun e => by linarith [hs e]
  have h1 := hC' s hs
  have h2 := GenusGraph.rhs7_lower hs' (genus_pos inp) hK
  simp only [thm7GraphPart] at h1
  simp only [cGamma, weight]
  linarith

/-- Status of the ledger obligations, as precise mathematical statements. -/
theorem defectObligations_status (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) :
    (∀ (fiberData : (E → ℝ) → MetricRelations),
      (∀ s, (fiberData s).hF = d.deltaOf s / 4 + (fiberData s).hTheta) →
      Nonempty (FiberDeltaBridge inp d))
    ∧ (∀ (_ : Theorem7Data inp d),
      ∃ C, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
        d.deltaOf s + 6 * d.logDetY s ≥ thm7GraphPart inp s - C)
    ∧ (∀ (_ : Theorem7Data inp d) (_ : LogLogDominated inp d),
      ∃ C', ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
        d.deltaOf s ≥ thm7GraphPart inp s - (1 / 2) * ∑ e, s e - C') :=
  ⟨fun fiberData hrel => ⟨fiberDeltaBridge_of_relF inp d fiberData hrel⟩,
    fun t7 => loglog_identified_in_defect inp d t7,
    fun t7 lld => loglog_dominated_by_linear inp d t7 lld⟩

/-- Ledger of what remains open for frontier #4. -/
def faltingsDefectOpenItems : List String :=
  [ "Fiberwise identification of the paper's δ(C_s) with MetricRelations.delta: REDUCED to verifying rel_F on each fiber (fiberDeltaBridge_of_relF)"
  , "Exact Faltings-correction = c_g + shift identification in degenerating families: needs FaltingsMetricComparison (Arakelov↔Faltings metric comparison, not in the 2021 paper)"
  , "The −6log|det Y| period term: EXACTLY IDENTIFIED, not absorbed (loglog_identified_in_defect needs only Theorem7Data; loglog_dominated_by_linear needs + LogLogDominated)"
  , "Discharging the named analytic inputs: Theorem7Data (§6 asymptotic analysis) and LogLogDominated (period-matrix loglog estimate p.83). The graph inputs (g_Γ, w_e, μ′, c(Γ), Lemma 6) are CONSTRUCTED and PROVED in Faltings/Degenerating/Graph/"
  ]

end ArithCoh.Faltings.Degenerating
