module

public import RequestProject.Faltings.Calculus.EllipticCurves_Arith
public import RequestProject.Faltings.Calculus.EllipticCurves_Lemma1
public import Mathlib.Tactic.Ring

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: THEOREM 7

For a semistable genus-1 model:
(a) `(K_X · ω_X) = 0` — proved here by bilinearity from the named fibre
    geometry (`K_X` fibral, `ω_X ⊥` components);
(b) `(ω_X · ω_X) = −Σ_v V_v` — the paper's moduli-stack computation (named),
    with the archimedean term rewritten via the genus-1 `δ` (proved).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (X : Formal.ArithmeticSurface) (Div : Type) [AddCommGroup Div] [Module ℝ Div]
  [DecidableEq Div]
variable (ιf ιi : Type) [Fintype ιf] [Fintype ιi]

/-- Theorem 7a: `(K_X · ω_X) = 0`. -/
public theorem thm7a_canonical_omega
    (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ)
    (FG : FibreGeometry X Div ιf ιi D components coeffs) :
    D.ip.pair D.canonicalDiv D.relDualizing = 0 := by
  rw [FG.canon_fibral, calcPairing_pair_sum_left Div D.ip]
  rw [Finset.sum_eq_zero]
  intro c hc
  rw [D.ip.smul_left, D.ip.symm c D.relDualizing, FG.omega_ortho c hc, mul_zero]

/-- Theorem 7b: `(ω_X · ω_X) = −Σ_v V_v`. -/
public theorem thm7b_noether (D : GenusOneArithmeticData X Div ιf ιi)
    (N : NoetherInput X Div ιf ιi D) :
    D.ip.pair D.relDualizing D.relDualizing = -totalNoetherV X Div ιf ιi D :=
  N.noether_formula

/-- The archimedean local term via the Faltings invariant:
    `V_v = e_v·(δ(X_v)/12 − (1/3)log(2π))` (proved from the named
    identification and Lemma (c)). -/
public theorem archV_via_delta (D : GenusOneArithmeticData X Div ιf ιi)
    (N : NoetherInput X Div ιf ιi D)
    (A : ∀ v : ιi, GenusOneAnalyticInput (D.torus v)) (v : ιi) :
    D.archV v = D.e v
      * ((D.torus v).faltingsDelta / 12 - (1 / 3) * Real.log (2 * Real.pi)) := by
  rw [N.archV_id v, (A v).deltaFormula]
  ring

/-- The infinite-place Noether sum in `δ`-form. -/
public theorem noether_delta_form (D : GenusOneArithmeticData X Div ιf ιi)
    (N : NoetherInput X Div ιf ιi D)
    (A : ∀ v : ιi, GenusOneAnalyticInput (D.torus v)) :
    ∑ v : ιi, D.archV v = ∑ v : ιi, D.e v
      * ((D.torus v).faltingsDelta / 12 - (1 / 3) * Real.log (2 * Real.pi)) := by
  apply Finset.sum_congr rfl
  intro v _
  exact archV_via_delta X Div ιf ιi D N A v

end ArithCoh.Faltings.Calculus
