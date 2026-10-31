module

public import RequestProject.Theta.Surface.FaltingsThetaPic
public import RequestProject.Theta.Surface.ResearchProps

/-!
# Riemann's vanishing theorem with multiplicities (classical input for the D04 cut)

A separate Prop, **`RiemannVanishingMult h`**, on top of the classical interface
`RiemannClassical` (`FaltingsThetaPic.lean`, unchanged): for `e ∈ ℂ^g` with `θ(AJ(·) − e) ≢ 0`, the
zero divisor of `P ↦ θ(AJ(P) − e)` (orders read on holomorphic local lifts of `AJ`,
`thetaPullbackOrderChain`) is an effective divisor `D = P₁ + … + P_g` of degree `g` with
`AJ(P₁) + … + AJ(P_g) = [e] − κ` (Riemann's vanishing theorem, in the convention `Θ = W_{g−1} + κ` of
`RiemannClassical`; `Θ = −Θ`).
-/

@[expose] public noncomputable section

open Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

/-- `L` is a holomorphic local lift of the Abel–Jacobi map on `U` in the chart `i`. -/
def IsAJLiftChain (m : NondegChainMarking S κ) (p₀ : M) (i : S.ι) (U : Set ℂ) (L : ℂ → κ → ℂ) :
    Prop :=
  IsOpen U ∧ U ⊆ (S.chart i).target ∧ DifferentiableOn ℂ L U ∧
    ∀ z ∈ U, Jac.mk _ (L z) = m.abelJacobi p₀ ((S.chart i).symm z)

/-- The order of vanishing of `θ(AJ(·) − e)` at `p`, read on holomorphic local lifts in the chosen
chart at `p`. -/
def thetaPullbackOrderChain (m : NondegChainMarking S κ) (p₀ : M) (e : κ → ℂ) (p : M) : ℕ∞ :=
  sInf {n | ∃ U L, m.IsAJLiftChain p₀ (atlasChartIdx S p) U L ∧
    S.chart (atlasChartIdx S p) p ∈ U ∧
    analyticOrderAt (fun z => riemannTheta m.periodMatrix (L z - e))
      (S.chart (atlasChartIdx S p) p) = n}

open scoped Classical in
/-- **Riemann's vanishing theorem with multiplicities** (classical; Prop only): if
`θ(AJ(·) − e) ≢ 0`, its zero divisor is `P₁ + … + P_g` with `AJ(P₁) + … + AJ(P_g) = [e] − κ`. -/
def RiemannVanishingMult {m : NondegChainMarking S κ} {p₀ : M} (h : RiemannClassical m p₀) :
    Prop :=
  ∀ e : κ → ℂ, (∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix) →
    ∃ D : Fin (genus S) → M, m.ajSum p₀ D = Jac.mk _ e - riemannConstant h ∧
      ∀ p, m.thetaPullbackOrderChain p₀ e p = ((Finset.univ.filter fun j => D j = p).card : ℕ∞)

end NondegChainMarking

end ArithCoh.Theta
