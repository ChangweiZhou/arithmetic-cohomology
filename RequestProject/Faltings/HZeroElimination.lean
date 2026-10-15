import RequestProject.Faltings.NoetherToRRReverse

/-!
# Faltings 1984, Theorem 3: hZero is a normalization, not a geometric gap

The hypothesis `hZero : chi 0 = chiO` in `NoetherToRRReverse.lean` does not
record any geometric input. It is the definitional link between the abstract
absolute constant `chiO` and the value of the Euler characteristic at the
zero divisor.

Mathematical justification (Faltings 1984, §4, Theorem 3):
the Riemann–Roch formula `χ(D) = ½(D, D−ω) + χ(O_X)` at `D = 0` reads
`χ(0) = χ(O_X)`, which holds because the zero Arakelov divisor *is* the
structure sheaf `O_X` with trivial metric — both sides denote the same
object. The paper's induction base case ("the assertion is true for the
zero divisor") is this identity, not a theorem requiring proof.

Consequences:
- In the Calculus track, this link is already bundled as data:
  `RRData.chiO_eq : R.chi 0 = R.chiO`
  (`Faltings/Calculus/ArithmeticRiemannRoch_Defs.lean`).
- Here we eliminate `hZero` as an independent hypothesis by instantiating
  the absolute constant as `chi 0` itself; `hZero` is then discharged by
  `rfl`. This is the same pattern by which `hMetricSerre` was eliminated
  (proved from RR via `metric_serre_of_rr_global`) rather than assumed.

What this does NOT do: it does not compute the *value* of `chi 0`.
That value is fixed downstream by metric Serre (`chi 0 = chi omega`,
proved) together with Noether (`12 * chi omega = omega² + δ`, named).
`hZero` itself contributes no independent geometric information.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- RR on a finite chain of allowed operations, with the absolute constant
    taken to be `chi 0`. No `hZero` hypothesis: it is `rfl`. -/
theorem rr_of_three_local_insertion_rules_chi0
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ)
    (horizontal vertical infinite : D → Prop)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (steps : List D)
    (hSteps : ∀ c ∈ steps, horizontal c ∨ vertical c ∨ infinite c) :
    chi steps.sum = rrQuadratic I omega (chi 0) steps.sum :=
  rr_of_three_local_insertion_rules I omega chi (chi 0)
    horizontal vertical infinite rfl
    hHorizontal hVertical hInfinite steps hSteps

/-- Global RR with the absolute constant `chi 0`. No `hZero` hypothesis. -/
theorem rr_of_three_local_insertion_rules_global_chi0
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ)
    (horizontal vertical infinite : D → Prop)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (d : D) :
    chi d = I.pair d (d - omega) / 2 + chi 0 :=
  rr_of_three_local_insertion_rules_global I omega chi (chi 0)
    horizontal vertical infinite rfl
    hHorizontal hVertical hInfinite hDecompose d

/-- Metric Serre duality from RR, with no `hZero` hypothesis. -/
theorem metric_serre_of_rr_global_chi0
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ)
    (horizontal vertical infinite : D → Prop)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d) :
    chi 0 = chi omega :=
  metric_serre_of_rr_global I omega chi (chi 0)
    horizontal vertical infinite rfl
    hHorizontal hVertical hInfinite hDecompose

end ArithCoh.Faltings
