module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — Theorem 3: arithmetic Riemann–Roch

`χ(ℒ) = ½(ℒ, ℒ − ω_X) + χ(𝒪_X)`.
Faltings' proof: both sides agree on `0` and change equally under the three
generators (fibre components via adjunction, sections via Theorem 1 iii +
residue, infinite fibres via Theorem 1 ii). The three change-laws are the
named geometric inputs; the induction is proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable {dd : DetData Div}

/-- The three generator kinds moving Arakelov divisors. -/
public structure RRGenerators (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  isFibreComp : Div → Prop
  isSection : Div → Prop
  isInfFibre : Div → Prop
  induction : ∀ (P : Div → Prop), P 0 →
    (∀ D C, P D → isFibreComp C → P (D + C)) →
    (∀ D Q, P D → isSection Q → P (D + Q)) →
    (∀ D F (r : ℝ), P D → isInfFibre F → P (D + r • F)) → ∀ D, P D

/-- The right-hand side `½(D, D − ω) + χ(𝒪)`. -/
@[expose] public def rrRHS (chi0 : ℝ) (D : Div) : ℝ :=
  (1/2) * S.pair D (D - S.omega) + chi0

/-- The arithmetic Euler characteristic plus the three change-laws
    (adjunction for fibres, Theorem 1 iii + residue for sections,
    Theorem 1 ii for infinite fibres). Named geometric inputs. -/
public structure RRData (rg : RRGenerators Div) where
  chi : MetrizedBundle Div → ℝ
  chi_fibre : ∀ D C, rg.isFibreComp C →
    chi (MetrizedBundle.canonical (D + C)) - chi (MetrizedBundle.canonical D)
    = rrRHS S (chi (MetrizedBundle.canonical 0)) (D + C)
      - rrRHS S (chi (MetrizedBundle.canonical 0)) D
  chi_section : ∀ D P, rg.isSection P →
    chi (MetrizedBundle.canonical (D + P)) - chi (MetrizedBundle.canonical D)
    = rrRHS S (chi (MetrizedBundle.canonical 0)) (D + P)
      - rrRHS S (chi (MetrizedBundle.canonical 0)) D
  chi_inffibre : ∀ D F (r : ℝ), rg.isInfFibre F →
    chi (MetrizedBundle.canonical (D + r • F)) - chi (MetrizedBundle.canonical D)
    = rrRHS S (chi (MetrizedBundle.canonical 0)) (D + r • F)
      - rrRHS S (chi (MetrizedBundle.canonical 0)) D

variable {rg : RRGenerators Div} (rr : RRData S rg)

/-- Base case: both sides equal `χ(𝒪)` on the zero divisor. -/
public theorem rr_base :
    rr.chi (MetrizedBundle.canonical 0)
      = rrRHS S (rr.chi (MetrizedBundle.canonical 0)) 0 := by
  rw [rrRHS, S.toCalcPairing.pair_zero_left]; ring

/-- Theorem 3 (arithmetic Riemann–Roch), by generator induction. -/
public theorem arithmetic_riemann_roch (D : Div) :
    rr.chi (MetrizedBundle.canonical D)
      = rrRHS S (rr.chi (MetrizedBundle.canonical 0)) D := by
  refine rg.induction (fun D =>
    rr.chi (MetrizedBundle.canonical D)
      = rrRHS S (rr.chi (MetrizedBundle.canonical 0)) D) ?_ ?_ ?_ ?_ D
  · exact rr_base S rr
  · intro D C hD hC
    have h := rr.chi_fibre D C hC
    linarith
  · intro D P hD hP
    have h := rr.chi_section D P hP
    linarith
  · intro D F r hD hF
    have h := rr.chi_inffibre D F r hF
    linarith

end ArithCoh.Faltings.Calculus.Formal
