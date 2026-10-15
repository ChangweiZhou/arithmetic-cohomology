module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics
public import RequestProject.Archimedean.DeligneConstant_Lemma3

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
delta). Recorded, not proved. -/
public structure FiberDeltaBridge {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp) where
  fiberData : (E → ℝ) → MetricRelations
  fiber_eq : ∀ s, (fiberData s).delta = d.deltaOf s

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

/-- Honest ledger of what remains open for frontier #4 after this paper's
contribution. -/
public def faltingsDefectOpenItems : List String :=
  [ "Fiberwise identification of the paper's δ(C_s) with MetricRelations.delta beyond the named FiberDeltaBridge"
  , "Exact Faltings-correction = c_g + shift identification in degenerating families (needs the graph Green data)"
  , "Unifying the loglog period term −6log|det Y| with the ledger's defect bookkeeping"
  , "Discharging the named analytic inputs: Theorem7Data, Lemma6Data, LogLogDominated, GraphGreenData"
  ]

end ArithCoh.Faltings.Degenerating
