import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen

/-! # d5. `faltingsDelta` and `FaltingsDeltaSpec.unique` (N lane, milestone M16, row D04)

Faltings 1984, §3, p.402 [p✓]: for general points `P₁, …, P_g, Q` of `X = X_w`,
`‖θ‖(P₁ + … + P_g - Q) = exp(-δ(X)/8) · ‖det ω_j(P_k)‖ / Π_{j<k} G(P_j,P_k) · Π_j G(P_j,Q)`,
with `(ω_j)` an orthonormal basis of `Γ(X, Ω¹)` and `Ω¹` carrying its Arakelov metric.

## What is concrete, what is a parameter

* `G` is the built multiplicative Green function `complexFibreMultiplicativeGreen` of the
  complex fibre at `σ`, for the area density `A` (Faltings uses `A = μ_Ar`; M3 supplies it).
* `thetaNorm Pt Q = ‖θ‖(P₁+…+P_g - Q)` (D02, Θ lane) and `detNorm Pt = ‖det ω_j(P_k)‖`
  (G01/G05) are not built yet. They are **parameters** (not structure fields) of every
  declaration here; the instance D04 (M8c) substitutes the Θ lane's definitions.
* `faltingsDelta` is a **definition**: `-8 log(‖θ‖ / R)` at a general configuration chosen
  once (`Classical.choose`), where `R = ‖det‖ · Π_j G(P_j,Q) / Π_{j<k} G(P_j,P_k)`.

## The spec

`FaltingsDeltaSpec` has fields `delta`, `exists_general`, `formula` (the displayed identity
at every general configuration). `FaltingsDeltaSpec.unique` proves `S.delta = faltingsDelta …`
for every spec: the field `delta` is not free (rule (f)3). Proving that a spec exists is
exactly the remaining D04 work: independence of the formula from `Q` and from the `P_j`.

Per roadmap §4 d5, until the instance D04 exists no theorem may take a `FaltingsDeltaSpec`
as a free hypothesis; this file only proves facts *about* specs (uniqueness, the formula
for `faltingsDelta`).

`m5DeltaF` (RP/Archimedean/M5DeltaDefect.lean) is the Mumford norm defect, not this δ; it is
related to `faltingsDelta` by N14 (see rr/FaltingsIfaceMumford.lean, "theorems-to-be").
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean
open scoped BigOperators

namespace ArithCoh.Faltings.Noether

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsIfaceDeltaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (g : ℕ)
  (thetaNorm : (Fin g → ComplexRationalPoint C σ) → ComplexRationalPoint C σ → ℝ)
  (detNorm : (Fin g → ComplexRationalPoint C σ) → ℝ)

/-- The Green factor and determinant of p.402:
`R(P, Q) = ‖det ω_j(P_k)‖ · Π_j G(P_j, Q) / Π_{j<k} G(P_j, P_k)`. -/
def faltingsDeltaRatio (Pt : Fin g → ComplexRationalPoint C σ)
    (Q : ComplexRationalPoint C σ) : ℝ :=
  detNorm Pt * (∏ j, complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Pt j) Q) /
    ∏ j, ∏ k ∈ Finset.Ioi j,
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Pt j) (Pt k)

/-- General position: `‖θ‖ ≠ 0`, `‖det‖ ≠ 0`, the `P_j` distinct, `Q ∉ {P_j}`. -/
def FaltingsDeltaGeneral (Pt : Fin g → ComplexRationalPoint C σ)
    (Q : ComplexRationalPoint C σ) : Prop :=
  0 < thetaNorm Pt Q ∧ 0 < detNorm Pt ∧ Function.Injective Pt ∧ ∀ j, Q ≠ Pt j

/-- `-8 log(‖θ‖(P - Q) / R(P, Q))`: the value of δ read off at one configuration. -/
def faltingsDeltaAt (Pt : Fin g → ComplexRationalPoint C σ)
    (Q : ComplexRationalPoint C σ) : ℝ :=
  -8 * Real.log (thetaNorm Pt Q / faltingsDeltaRatio C σ hSmooth P A hConnected g detNorm Pt Q)

open Classical in
/-- **d5. Faltings' δ(X_σ)** (p.402), read off at a general configuration chosen once.
It is `0` if no general configuration exists (then no spec exists either). -/
def faltingsDelta : ℝ :=
  if h : ∃ Pt Q, FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q then
    faltingsDeltaAt C σ hSmooth P A hConnected g thetaNorm detNorm h.choose h.choose_spec.choose
  else 0

/-- **The p.402 characterization of δ(X)**: `δ` such that, at every general configuration,
`‖θ‖(P₁+…+P_g - Q) = exp(-δ/8) · ‖det ω_j(P_k)‖ · Π_j G(P_j,Q) / Π_{j<k} G(P_j,P_k)`,
and a general configuration exists. Instance: D04 (M8c). -/
structure FaltingsDeltaSpec where
  delta : ℝ
  exists_general : ∃ Pt Q, FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q
  formula : ∀ Pt Q, FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q →
    thetaNorm Pt Q =
      Real.exp (-delta / 8) * faltingsDeltaRatio C σ hSmooth P A hConnected g detNorm Pt Q

/-- At a general configuration the ratio `R(P, Q)` is positive. -/
theorem faltingsDeltaRatio_pos (Pt : Fin g → ComplexRationalPoint C σ)
    (Q : ComplexRationalPoint C σ)
    (hgen : FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q) :
    0 < faltingsDeltaRatio C σ hSmooth P A hConnected g detNorm Pt Q := by
  obtain ⟨-, hdet, hinj, hQ⟩ := hgen
  unfold faltingsDeltaRatio
  apply div_pos
  · apply mul_pos hdet
    exact Finset.prod_pos fun j _ =>
      complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected (Pt j) Q (hQ j)
  · refine Finset.prod_pos fun j _ => Finset.prod_pos fun k hk => ?_
    apply complexFibreMultiplicativeGreen_pos
    intro hkj
    have := hinj hkj
    rw [Finset.mem_Ioi] at hk
    exact absurd this (ne_of_gt hk)

variable {C σ hSmooth P A hConnected g thetaNorm detNorm}

/-- A spec's `delta` is the value read off at ANY general configuration. -/
theorem FaltingsDeltaSpec.delta_eq_at
    (S : FaltingsDeltaSpec C σ hSmooth P A hConnected g thetaNorm detNorm)
    (Pt : Fin g → ComplexRationalPoint C σ) (Q : ComplexRationalPoint C σ)
    (hgen : FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q) :
    S.delta = faltingsDeltaAt C σ hSmooth P A hConnected g thetaNorm detNorm Pt Q := by
  have hR := faltingsDeltaRatio_pos C σ hSmooth P A hConnected g thetaNorm detNorm Pt Q hgen
  have hf := S.formula Pt Q hgen
  unfold faltingsDeltaAt
  rw [hf, mul_div_assoc, div_self hR.ne', mul_one, Real.log_exp]
  ring

/-- **`FaltingsDeltaSpec.unique`**: the field `delta` of any spec is `faltingsDelta`. -/
theorem FaltingsDeltaSpec.unique
    (S : FaltingsDeltaSpec C σ hSmooth P A hConnected g thetaNorm detNorm) :
    S.delta = faltingsDelta C σ hSmooth P A hConnected g thetaNorm detNorm := by
  have h := S.exists_general
  unfold faltingsDelta
  rw [dif_pos h]
  exact S.delta_eq_at _ _ h.choose_spec.choose_spec

/-- Two specs have the same `delta`. -/
theorem FaltingsDeltaSpec.unique'
    (S S' : FaltingsDeltaSpec C σ hSmooth P A hConnected g thetaNorm detNorm) :
    S.delta = S'.delta := by
  rw [S.unique, S'.unique]

/-- Given a spec, `faltingsDelta` satisfies the p.402 identity at every general
configuration. -/
theorem faltingsDelta_formula
    (S : FaltingsDeltaSpec C σ hSmooth P A hConnected g thetaNorm detNorm)
    (Pt : Fin g → ComplexRationalPoint C σ) (Q : ComplexRationalPoint C σ)
    (hgen : FaltingsDeltaGeneral C σ g thetaNorm detNorm Pt Q) :
    thetaNorm Pt Q =
      Real.exp (-faltingsDelta C σ hSmooth P A hConnected g thetaNorm detNorm / 8) *
        faltingsDeltaRatio C σ hSmooth P A hConnected g detNorm Pt Q := by
  rw [← S.unique]
  exact S.formula Pt Q hgen

end ArithCoh.Faltings.Noether
