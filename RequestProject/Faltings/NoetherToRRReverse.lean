import RequestProject.Faltings.RRVariation

/-!
# Reverse §6 -> §4: Noether's absolute constant and Faltings's RR induction

This is the exact terminal induction, NOT a substitute for the geometric
input. The three step rules are the archimedean-scaling, vertical-fibre,
and horizontal-section changes of Faltings 1984, pp. 405-406.
Only those three cases are assumed, never the RR identity for arbitrary
pairs of divisors. A separate finite decomposition hypothesis is required
to reach each original divisor.

The §6 Noether input fixes chi(O) once a METRIC Serre comparison has
identified it with chi(omega); Picard-class Serre duality alone does not
imply that metric equality. All geometric producers remain explicit.
Do not import this file into the root without a focused Lean check.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- Arithmetic RR on a finite chain of allowed actual divisor operations.
The numeric variation is reused from RRVariation, rather than reproved. -/
theorem rr_of_three_local_insertion_rules
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ) (chiO : ℝ)
    (horizontal vertical infinite : D → Prop)
    (hZero : chi 0 = chiO)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (steps : List D)
    (hSteps : ∀ c ∈ steps, horizontal c ∨ vertical c ∨ infinite c) :
    chi steps.sum = rrQuadratic I omega chiO steps.sum := by
  -- Streamlined: combine the three identically-shaped local rules into one.
  have hStep : ∀ d c, (horizontal c ∨ vertical c ∨ infinite c) →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2 := by
    intro d c hc
    rcases hc with hh | hv | ha
    · exact hHorizontal d c hh
    · exact hVertical d c hv
    · exact hInfinite d c ha
  suffices aux : ∀ (xs : List D),
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) →
      chi xs.sum = rrQuadratic I omega chiO xs.sum from aux steps hSteps
  intro xs
  induction xs with
  | nil =>
      intro _
      simpa only [List.sum_nil] using
        hZero.trans (rrQuadratic_zero I omega chiO).symm
  | cons c cs ih =>
      intro hAllowed
      have hc : horizontal c ∨ vertical c ∨ infinite c :=
        hAllowed c (by simp)
      have hTail : ∀ e ∈ cs, horizontal e ∨ vertical e ∨ infinite e := by
        intro e he
        exact hAllowed e (by simp [he])
      have hPrev := ih hTail
      have hInc :
          chi (cs.sum + c) - chi cs.sum =
            I.pair c (2 • cs.sum + c - omega) / 2 :=
        hStep cs.sum c hc
      have hQuad := rrQuadratic_vertical_step I omega chiO cs.sum c
      have hNext : chi (cs.sum + c) =
          rrQuadratic I omega chiO (cs.sum + c) := by
        linarith
      simpa only [List.sum_cons, add_comm c cs.sum] using hNext

/-- The global RR conclusion follows from the three LOCAL step rules and
an actual finite decomposition of each Arakelov divisor into allowed
section/component/infinite-fibre operations. No universal RR increment
has been assumed. -/
theorem rr_of_three_local_insertion_rules_global
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ) (chiO : ℝ)
    (horizontal vertical infinite : D → Prop)
    (hZero : chi 0 = chiO)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (d : D) :
    chi d = I.pair d (d - omega) / 2 + chiO := by
  obtain ⟨xs, hAllowed, hSum⟩ := hDecompose d
  have h := rr_of_three_local_insertion_rules I omega chi chiO
    horizontal vertical infinite hZero hHorizontal hVertical hInfinite xs hAllowed
  rw [hSum, rrQuadratic] at h
  exact h

/-- Metric Serre duality as a consequence of RR. Evaluating the RR formula
    at `d = omega` gives `chi omega = chiO`, so with `hZero : chi 0 = chiO`
    we obtain `chi 0 = chi omega`. This eliminates `hMetricSerre` as an
    independent hypothesis. -/
theorem metric_serre_of_rr_global
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ) (chiO : ℝ)
    (horizontal vertical infinite : D → Prop)
    (hZero : chi 0 = chiO)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d) :
    chi 0 = chi omega := by
  have hRR := rr_of_three_local_insertion_rules_global
    I omega chi chiO horizontal vertical infinite
    hZero hHorizontal hVertical hInfinite hDecompose
  have hOmega : chi omega = I.pair omega (omega - omega) / 2 + chiO := hRR omega
  rw [sub_self, I.zero_right] at hOmega
  rw [hOmega]
  simp [hZero]

/-- Reverse §6-to-§4 endpoint. An independently constructed Noether
formula for chi(omega), together with METRIC Serre's chi(O)=chi(omega),
fixes the absolute constant in the full divisor RR induction.
This does not use RR to manufacture Noether or the Serre isometry. -/
theorem rr_with_noether_constant_of_three_rules
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ)
    (chiOmega omegaSquare finiteDelta infiniteDelta : ℝ)
    (horizontal vertical infinite : D → Prop)
    (hMetricSerre : chi 0 = chiOmega)
    (hNoether : 12 * chiOmega = omegaSquare + finiteDelta + infiniteDelta)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (d : D) :
    chi d = I.pair d (d - omega) / 2 +
      (omegaSquare + finiteDelta + infiniteDelta) / 12 := by
  have hRR := rr_of_three_local_insertion_rules_global
    I omega chi chiOmega horizontal vertical infinite
    hMetricSerre hHorizontal hVertical hInfinite hDecompose d
  have hConstant :
      chiOmega = (omegaSquare + finiteDelta + infiniteDelta) / 12 := by
    linarith
  rw [hConstant] at hRR
  exact hRR

end ArithCoh.Faltings
