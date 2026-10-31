module

public import RequestProject.Theta.Support.RiemannLift
public import RequestProject.Theta.Support.RiemannLogDeriv

/-!
# Riemann's theorem, layer R2 (surface part): the single-valued function `G_u` on `M ∖ Z_e`

Plan step R2 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `NondegChainMarking.corrLogDeriv m p₀ e u : M → ℂ`: `p ↦ thetaLogDerivCorr Ω (ℓ − e) u` for a chosen
  lift `ℓ` of `AJ(p)`;
* **`corrLogDeriv_eq_of_lift`**: off the zeros it agrees with the value on *any* local lift, so it is
  a well-defined (single-valued) function: no cut of `M` along the marking loops is needed;
* `IsAJLiftChain.hasDerivAt_theta`: `(θ(L − e))′ = Dθ(L − e)(ω)` (chain rule, `L′ = ω`);
* **`logDeriv_theta_eq_corr`**: in a chart,
  `f′/f = thetaLogDerivCorr(L − e)(ω) − 2πi ⟨Y⁻¹ Im(L − e), ω⟩`, the decomposition that turns the
  residue sum into a Stokes integral.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

variable (m p₀) in
/-- **The corrected logarithmic derivative on `M`**, `G_u(p) = ∂_u log θ(ℓ − e) + 2πi ⟨Y⁻¹ Im(ℓ − e), u⟩`
for a chosen lift `ℓ` of `AJ(p)`. -/
def corrLogDeriv (e u : κ → ℂ) (p : M) : ℂ :=
  thetaLogDerivCorr m.periodMatrix ((Jac.mk_surjective _ (m.abelJacobi p₀ p)).choose - e) u

/-- **`G_u` is single-valued**: off the zeros it is the value on any lift. -/
theorem corrLogDeriv_eq_of_lift (e u : κ → ℂ) {p : M} {ℓ : κ → ℂ}
    (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ p) (hθ : riemannTheta m.periodMatrix (ℓ - e) ≠ 0) :
    m.corrLogDeriv p₀ e u p = thetaLogDerivCorr m.periodMatrix (ℓ - e) u := by
  set ℓ₀ := (Jac.mk_surjective _ (m.abelJacobi p₀ p)).choose
  have h₀ : Jac.mk _ ℓ₀ = m.abelJacobi p₀ p := (Jac.mk_surjective _ _).choose_spec
  have hv : ℓ₀ - ℓ ∈ periodLattice m.periodMatrix := (Jac.mk_eq_mk_iff _ _ _).1 (h₀.trans hℓ.symm)
  have : ℓ₀ - e = (ℓ - e) + (ℓ₀ - ℓ) := by abel
  unfold corrLogDeriv
  rw [this, thetaLogDerivCorr_add_periodLattice m.isSiegel hv _ _ hθ]

theorem IsAJLiftChain.corrLogDeriv_eq {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    (h : m.IsAJLiftChain p₀ i U L) (e u : κ → ℂ) {z : ℂ} (hz : z ∈ U)
    (hθ : riemannTheta m.periodMatrix (L z - e) ≠ 0) :
    m.corrLogDeriv p₀ e u ((S.chart i).symm z) = thetaLogDerivCorr m.periodMatrix (L z - e) u :=
  corrLogDeriv_eq_of_lift e u (h.mk_eq hz) hθ

/-- The chain rule for `θ(L(·) − e)`. -/
theorem IsAJLiftChain.hasDerivAt_theta {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ} {ω : ℂ → κ → ℂ}
    (_h : m.IsAJLiftChain p₀ i U L) (hL : ∀ w ∈ U, HasDerivAt L (ω w) w) (e : κ → ℂ) {z : ℂ}
    (hz : z ∈ U) :
    HasDerivAt (fun w => riemannTheta m.periodMatrix (L w - e))
      (fderiv ℂ (riemannTheta m.periodMatrix) (L z - e) (ω z)) z := by
  have hθ := ((riemannTheta_differentiable m.isSiegel.2) (L z - e)).hasFDerivAt
  have := hθ.comp_hasDerivAt z ((hL z hz).sub_const e)
  simpa using this

/-- **The decomposition of `f′/f`** into the single-valued corrected part and the smooth term. -/
theorem IsAJLiftChain.logDeriv_theta_eq_corr {i : S.ι} {U : Set ℂ} {L : ℂ → κ → ℂ}
    {ω : ℂ → κ → ℂ} (h : m.IsAJLiftChain p₀ i U L) (hL : ∀ w ∈ U, HasDerivAt L (ω w) w)
    (e : κ → ℂ) {z : ℂ} (hz : z ∈ U) :
    deriv (fun w => riemannTheta m.periodMatrix (L w - e)) z /
        riemannTheta m.periodMatrix (L z - e) =
      thetaLogDerivCorr m.periodMatrix (L z - e) (ω z) -
        2 * π * I * thetaImCorr m.periodMatrix (L z - e) (ω z) := by
  rw [(h.hasDerivAt_theta hL e hz).deriv, thetaLogDerivCorr, thetaLogDeriv]
  ring

end NondegChainMarking

end ArithCoh.Theta
