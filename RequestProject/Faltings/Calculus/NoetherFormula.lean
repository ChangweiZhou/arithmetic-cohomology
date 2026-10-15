module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RequestProject.Faltings.Calculus.NoetherFormula_Lemma1
public import RequestProject.Faltings.Calculus.NoetherFormula_Lemma2

/-!
# §6 Noether's formula — assembly (thin)

**Theorem 6** (Faltings, "Calculus on Arithmetic Surfaces", §6): for a
semi-stable regular curve `p : X → B = Spec(R)`,
`12·λ̂(ω_X) = (ω_X, ω_X) + δ`, where `δ = Σ_v δ_v` with
`δ_v = log(q_v)·(# singular points of F_v)` for `v ∈ Sf` and
`δ_v = ε_v·(δ(X_v) + c)` for `v ∈ S∞` (`ε_v ∈ {1,2}`, `c` fixed).

The degree identity is the paper's deep moduli/theta conclusion
(`ArithmeticNoetherIdentity`, named). This assembly adds the exact
Theorem 6 statement, the defect-corrected discriminant, and the
**metric-defect bridge**: the archimedean part of `δ` is pinned to the
repo's Faltings delta invariant up to the fixed constant `c` — the
sharpest true statement for the DRR ledger's metric-defect entry.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

open ArithCoh.Archimedean.Wentworth

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {S : ArakelovSetup X Div}
variable {HP : HermPic} [AddCommGroup HP.L]

/-- **Theorem 6** (arithmetic Noether formula): `12·λ̂(ω_X) = (ω_X,ω_X) + δ`.
    The identity is the paper's §6 conclusion (named); the archimedean
    terms are the §3 δ-function values. -/
public theorem arithmetic_noether_formula (D : NoetherData X Div S HP)
    (hd : HermDeg HP) (hN : ArithmeticNoetherIdentity D hd) :
    12 * hd.hdeg D.lambdaOmega
      = S.pair S.omega S.omega + noetherDelta D.places :=
  hN.deg_eq

/-- Theorem 6's discriminant, with the archimedean defect in place of the
    raw δ-function values (the paper's final paragraph of §6). -/
@[expose] public def noetherDeltaDefect (P : NoetherPlaces)
    (A : ArchimedeanDefect P) : ℝ :=
  ∑ v : Fin P.nFin, P.logQ v * (P.singCount v : ℝ)
    + ∑ v : Fin P.nInf, A.defectInf v

/-- The defect-corrected discriminant against the raw one. -/
public theorem noether_delta_defect_eq (P : NoetherPlaces)
    (A : ArchimedeanDefect P) :
    noetherDeltaDefect P A
      = noetherDelta P + A.c * ∑ v : Fin P.nInf, P.epsInf v := by
  unfold noetherDeltaDefect noetherDelta
  have h1 : ∑ v : Fin P.nInf, A.defectInf v
      = ∑ v : Fin P.nInf, (P.epsInf v * P.deltaInf v + P.epsInf v * A.c) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [A.defect_eq v]; ring
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- **Metric-defect bridge** (sharpest true consequence for the DRR
    ledger): the archimedean contribution to the Noether discriminant is
    `Σ_v ε_v·(δ_F + c)` — the Faltings delta invariant up to the fixed
    normalization constant `c`. Conditional on the named bridge
    `deltaFnBridge`. -/
public theorem noether_metric_defect_bridge (D : NoetherData X Div S HP)
    (A : ArchimedeanDefect D.places) (B : BosonizationData)
    (hB : ∀ v : Fin D.places.nInf, deltaFnBridge B (D.places.deltaInf v)) :
    ∑ v : Fin D.places.nInf, A.defectInf v
      = ∑ v : Fin D.places.nInf,
          D.places.epsInf v * (B.faltingsDelta + A.c) :=
  archimedean_total_faltings D.places A B hB

end ArithCoh.Faltings.Calculus.Formal
