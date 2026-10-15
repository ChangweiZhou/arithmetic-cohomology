module

public import RequestProject.Faltings.Calculus.SurfaceData
public import RequestProject.Faltings.Calculus.CalcPairing
public import RequestProject.Faltings.Calculus.EllipticCurves_Torus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: arithmetic data

Theorem 7's setting: a semistable genus-1 model over `Spec R`, finite places
with `V_v = log(q_v)·n_v` (`n_v` = number of singular points of the fibre),
infinite places with archimedean terms `archV` and ramification `e_v`.
Uses the sibling formal track's `Formal.CalcPairing` (abstract symmetric
bilinear Arakelov pairing) and `Formal.ArithmeticSurface`.

Named hypotheses: `FibreGeometry` (Theorem 7a's fibre input) and `NoetherInput`
(Theorem 7b's moduli-stack computation).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (X : Formal.ArithmeticSurface) (Div : Type) [AddCommGroup Div] [Module ℝ Div]
  [DecidableEq Div]
variable (ιf ιi : Type) [Fintype ιf] [Fintype ιi]

/-- Arithmetic data for Theorem 7: semistable genus-1 model over `Spec R`. -/
public structure GenusOneArithmeticData where
  ip : Formal.CalcPairing Div
  genus_one : X.genus = 1
  canonicalDiv : Div
  relDualizing : Div
  q : ιf → ℝ
  q_pos : ∀ v, 1 < q v
  nSing : ιf → ℕ
  archV : ιi → ℝ
  e : ιi → ℝ
  torus : ιi → GenusOneTorus

/-- Finite-place local term `V_v = log(q_v)·n_v` (paper §7). -/
public def finLocalV (D : GenusOneArithmeticData X Div ιf ιi) (v : ιf) : ℝ :=
  Real.log (D.q v) * (D.nSing v : ℝ)

/-- Total Noether sum `Σ_v V_v` over finite and infinite places. -/
public def totalNoetherV (D : GenusOneArithmeticData X Div ιf ιi) : ℝ :=
  (∑ v : ιf, finLocalV X Div ιf ιi D v) + (∑ v : ιi, D.archV v)

/-- Named fibre geometry for Theorem 7a: `K_X` is a combination of fibre
    components, and `ω_X` is perpendicular to each component. -/
public structure FibreGeometry (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ) where
  canon_fibral : D.canonicalDiv = ∑ c ∈ components, coeffs c • c
  omega_ortho : ∀ c ∈ components, D.ip.pair D.relDualizing c = 0

/-- Named Noether computation for Theorem 7b (moduli-stack argument via
    Tate curves: `𝒪(Δ) ≅ π_*(ω_X)^{⊗12}`). -/
public structure NoetherInput (D : GenusOneArithmeticData X Div ιf ιi) where
  noether_formula : D.ip.pair D.relDualizing D.relDualizing
      = -totalNoetherV X Div ιf ιi D
  archV_id : ∀ v : ιi, D.archV v
      = -(D.e v) * (Real.log (2 * Real.pi) + Real.log (D.torus v).discNorm / 12)

/-- The pairing distributes over finite sums on the left. -/
public theorem calcPairing_pair_sum_left (ip : Formal.CalcPairing Div)
    (s : Finset Div) (f : Div → Div) (E : Div) :
    ip.pair (∑ c ∈ s, f c) E = ∑ c ∈ s, ip.pair (f c) E := by
  induction s using Finset.induction with
  | empty => simp [ip.pair_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ip.add_left, ih]

end ArithCoh.Faltings.Calculus
