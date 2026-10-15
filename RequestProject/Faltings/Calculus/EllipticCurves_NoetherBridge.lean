module

public import RequestProject.Faltings.Calculus.EllipticCurves_Arith
public import RequestProject.Faltings.Calculus.EllipticCurves_Lemma1

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: Theorem 7b proof structure

Theorem 7b: `(ω_X · ω_X) = −Σ_v V_v` for a semistable genus-1 model.

The paper's proof (p. 419):

> Over the moduli-stack M_{1,1} of stable elliptic curves the differential
> `ω = (2π)^{−12}Δ(τ)(dz)^{⊗12}` on `ℂ/⟨1,τ⟩` gives an isomorphism
> `𝒪(Δ) ≅ π_*(ω_X)^{⊗12}`, as can be seen from Tate's elliptic curves
> (p: X → M_{1,1} is the universal curve, and Δ is the discriminant locus).
> These volumes are then determined by the square integral of c, and we
> derive b).

## Proof decomposition

The argument has three steps, with the following status in the repo:

### Step 1: Discriminant isomorphism (ALGEBRAIC — exists in Mumford branch)

`Mumford/WeierstrassDiscriminant.lean` proves: for a Weierstrass model, the
discriminant section `Δ·ω₀^{⊗12}` of `ℒ^{⊗12}` (where `ℒ = π_*ω_X` is the
Hodge bundle) vanishes exactly along `div(Δ)`, giving the Mumford isomorphism
`ℒ^{⊗12} ≅ 𝒪(div Δ)`.

What remains: connect this to the Faltings §7 setting (the abstract
`GenusOneArithmeticData` and its `relDualizing`). This is a formalization
task, not a mathematical gap — the Weierstrass model gives an explicit
`GenusOneArithmeticData` with `relDualizing = ℒ`.

### Step 2: Archimedean computation (ANALYTIC — proved in §7 Lemma)

`EllipticCurves_Lemma1.lean` proves from `GenusOneAnalyticInput`:
- (a) the Green function `g(z₁,z₂) = log|θ(iτ,z₁−z₂)| − log‖η‖(τ)`,
- (c) `δ(X_v) = −log‖Δ‖(τ_v) − 8·log(2π)`.

The `NoetherInput.archV_id` field rewrites the archimedean local term as
`archV v = −e_v·(log(2π) + log‖Δ‖(τ_v)/12)`, which is the "square integral
of c" from the paper: the Petersson norm of `(2π)^{−12}Δ(τ)(dz)^{⊗12}`.

### Step 3: Degree computation (FORMAL — the remaining obligation)

Taking arithmetic degrees in the isomorphism `𝒪(Δ) ≅ ℒ^{⊗12}`:
- LHS: `deg 𝒪(Δ) = Σ_{v∈S_f} log(q_v)·n_v + Σ_{v∈S_∞} archV_v`
  (finite: discriminant valuation = number of singular points for
  multiplicative reduction; infinite: Step 2).
- RHS: `12 · deg ℒ = 12 · (1/12)·(ω_X·ω_X)`? 

More precisely, the paper derives `(ω_X·ω_X) = −Σ_v V_v` where the `V_v`
are the local discriminant contributions. The sign and normalization are
as in `NoetherInput.noether_formula`.

## Status

`NoetherInput.noether_formula` packages Steps 1–3 as a single named hypothesis.
Step 2 is proved. Step 1 exists in the Mumford branch (needs wiring).
Step 3 is formal degree arithmetic once Steps 1–2 are in place.

This file records the decomposition; the full end-to-end proof requires
wiring the Mumford discriminant to the §7 data (Step 1) and the degree
computation (Step 3).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Formal

variable (X : Formal.ArithmeticSurface) (Div : Type) [AddCommGroup Div] [Module ℝ Div]
  [DecidableEq Div]
variable (ιf ιi : Type) [Fintype ιf] [Fintype ιi]

/-- The three steps of the Theorem 7b proof, with their repo status.
    This is a documentation structure: it names exactly what each step
    requires, so the remaining work is precisely specified. -/
public structure Thm7bProofObligation (D : GenusOneArithmeticData X Div ιf ιi) where
  /-- Step 1: the discriminant isomorphism `𝒪(Δ) ≅ ℒ^{⊗12}` from the
      Mumford branch (`WeierstrassDiscriminant`), wired to the §7 data. -/
  discriminant_iso : True  -- placeholder: needs Mumford wiring
  /-- Step 2: the archimedean computation from the §7 Lemma.
      PROVED: `EllipticCurves_Lemma1` + `NoetherInput.archV_id`. -/
  archimedean : ∀ v : ιi, D.archV v
      = -(D.e v) * (Real.log (2 * Real.pi) + Real.log (D.torus v).discNorm / 12)
  /-- Step 3: the degree computation giving `(ω_X·ω_X) = −Σ_v V_v`. -/
  degree_comp : D.ip.pair D.relDualizing D.relDualizing
      = -totalNoetherV X Div ιf ιi D

/-- `NoetherInput` is exactly the Step-3 conclusion plus the Step-2 identity.
    So discharging `Thm7bProofObligation` (Steps 1–3) gives `NoetherInput`. -/
public def NoetherInput.ofProofObligation (D : GenusOneArithmeticData X Div ιf ιi)
    (P : Thm7bProofObligation X Div ιf ιi D) :
    NoetherInput X Div ιf ιi D where
  noether_formula := P.degree_comp
  archV_id := P.archimedean

end ArithCoh.Faltings.Calculus
