module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — Theorem 1: construction framework

**Paper reference**: Faltings 1984, Theorem 1, Proof (p. 396).

The paper constructs the metric on `det(RΓ(X, 𝒪(D)))` by induction:
- Start with an arbitrary metric on `det(RΓ(X, 𝒪))` (zero divisor).
- Property (iii) determines the metric on `det(RΓ(X, 𝒪(D)))` for all D,
  by building D up from 0 via addition/subtraction of points.

**Well-definedness**: "That the resulting metric does not depend on the
order of these operations is a consequence of the equality G(P,Q) = G(Q,P)."
(p. 396)

This file formalizes:
1. The **commutation condition** (formal consequence of Green's symmetry),
   in the target-indexed convention matching `add_point`.
2. The **two-step factorization** from `add_point`.
3. **Path independence**: the two orders give the same result.

The analytic input (Green's function symmetry) remains a named hypothesis.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable {dd : DetData Div}

/-- The commutation condition, in target-indexed convention.

    From `add_point`: the factor to go from `D` to `D+P` is `fibScale (D+P) P`.
    - Path 1 (P then Q): `fibScale (D+P) P * fibScale (D+P+Q) Q`
    - Path 2 (Q then P): `fibScale (D+Q) Q * fibScale (D+P+Q) P`

    Paper (p. 396): This equality is a consequence of G(P,Q) = G(Q,P). -/
public structure GreenSymmetry (dd : DetData Div) : Prop where
  comm : ∀ (D P Q : Div), dd.isPoint P → dd.isPoint Q →
    dd.fibScale (D + P) P * dd.fibScale (D + P + Q) Q
      = dd.fibScale (D + Q) Q * dd.fibScale (D + P + Q) P

/-- Two-step factorization via `add_point` (path: D → D+P → D+P+Q). -/
public theorem detScale_two_step
    (sys : DetSystem S dd)
    (D P Q : Div) (hP : dd.isPoint P) (hQ : dd.isPoint Q) :
    sys.detScale (MetrizedBundle.canonical (D + P + Q))
      = sys.detScale (MetrizedBundle.canonical D)
        * (dd.fibScale (D + P) P * dd.fibScale (D + P + Q) Q) := by
  have h1 := sys.add_point (D + P) P hP
  have h2 := sys.add_point (D + P + Q) Q hQ
  have e1 : (D + P) - P = D := by abel
  have e2 : (D + P + Q) - Q = D + P := by abel
  rw [e1] at h1
  rw [e2] at h2
  rw [h2, h1]
  ring

/-- Path independence: adding P then Q vs Q then P gives the same detScale.

    This is the formal content of "the resulting metric does not depend on
    the order of these operations" (p. 396). The proof uses GreenSymmetry
    to identify the two fibre-factor products. -/
public theorem detScale_path_independent
    (sys : DetSystem S dd) (gs : GreenSymmetry dd)
    (D P Q : Div) (hP : dd.isPoint P) (hQ : dd.isPoint Q) :
    sys.detScale (MetrizedBundle.canonical (D + P + Q))
      = sys.detScale (MetrizedBundle.canonical (D + Q + P)) := by
  -- It suffices to show both sides equal the same factorized expression.
  -- LHS via path P then Q; RHS via path Q then P.
  have hPQ := detScale_two_step S sys D P Q hP hQ
  have hQP := detScale_two_step S sys D Q P hQ hP
  -- hPQ : detScale(D+P+Q) = detScale(D) * (fibScale (D+P) P * fibScale (D+P+Q) Q)
  -- hQP : detScale(D+Q+P) = detScale(D) * (fibScale (D+Q) Q * fibScale (D+Q+P) P)
  have e2 : D + Q + P = D + P + Q := by abel
  -- Rewrite RHS using e2, then both sides are detScale(D+P+Q).
  -- It remains to show the factorized forms agree, which is GreenSymmetry.
  have hcomm := gs.comm D P Q hP hQ
  -- hcomm : fibScale (D+P) P * fibScale (D+P+Q) Q
  --       = fibScale (D+Q) Q * fibScale (D+P+Q) P
  -- Final step: show the Q-then-P factorization equals detScale(D+Q+P).
  -- hQP : detScale(D+Q+P) = detScale(D) * (fibScale (D+Q) Q * fibScale (D+Q+P) P)
  -- Rewrite D+Q+P as D+P+Q inside hQP, then take symm.
  have hQP2 : sys.detScale (MetrizedBundle.canonical D)
      * (dd.fibScale (D + Q) Q * dd.fibScale (D + P + Q) P)
      = sys.detScale (MetrizedBundle.canonical (D + Q + P)) := by
    have hfib : dd.fibScale (D + Q + P) P = dd.fibScale (D + P + Q) P := by rw [e2]
    rw [hfib] at hQP
    exact hQP.symm
  calc sys.detScale (MetrizedBundle.canonical (D + P + Q))
      = sys.detScale (MetrizedBundle.canonical D)
        * (dd.fibScale (D + P) P * dd.fibScale (D + P + Q) Q) := hPQ
    _ = sys.detScale (MetrizedBundle.canonical D)
        * (dd.fibScale (D + Q) Q * dd.fibScale (D + P + Q) P) := by rw [hcomm]
    _ = sys.detScale (MetrizedBundle.canonical (D + Q + P)) := hQP2

end ArithCoh.Faltings.Calculus.Formal
