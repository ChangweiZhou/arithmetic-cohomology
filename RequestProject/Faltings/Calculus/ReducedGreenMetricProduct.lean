import RequestProject.Faltings.Calculus.ReducedGreenMetricPrimitive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Faltings (1984) §2–3: explicit finite Green product metric factor

For distinct points p,q, the positive Arakelov Green function G(p,q)
is the norm of the canonical section of O(q) at p (pp.390,393).
At p=q it vanishes and log G is singular. Hence all results here
only insert a NEW point p∉S, and the reduced pair potential ignores
diagonal pairs.

This produces the literal positive PRODUCT of Green values along
finite reduced-divisor insertion, with uniqueness up to one global
normalization. It is not the determinant-of-cohomology metric
on a compact Riemann surface: the actual analytic G, its curvature
and normalization, the theta descent, and the geometric
determinant-line insertion isometry are not constructed here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {P : Type*} [DecidableEq P]

/-- The positive finite Green pair metric factor derived from
off-diagonal logarithms, not supplied as an abstract metric field. -/
def reducedGreenProductScale (G : P → P → ℝ) (S : Finset P) : ℝ :=
  reducedGreenNormScale (fun p q => Real.log (G p q)) S

@[simp] theorem reducedGreenProductScale_empty (G : P → P → ℝ) :
    reducedGreenProductScale G (∅ : Finset P) = 1 := by
  simp [reducedGreenProductScale, reducedGreenNormScale]

theorem reducedGreenProductScale_pos (G : P → P → ℝ)
    (S : Finset P) :
    0 < reducedGreenProductScale G S :=
  reducedGreenNormScale_pos _ _

/-- The actual finite divisor's point-fibre Green product at p.
Every factor is evaluated OFF the diagonal. -/
def greenPointFibreProduct (G : P → P → ℝ)
    (S : Finset P) (p : P) : ℝ :=
  ∏ q ∈ S, G p q

/-- Its strict positivity is derived from the positive off-diagonal
Green function, with no separate positivity postulate about products. -/
theorem greenPointFibreProduct_pos
    (G : P → P → ℝ)
    (hPos : ∀ p q, p ≠ q → 0 < G p q)
    (S : Finset P) (p : P) (hp : p ∉ S) :
    0 < greenPointFibreProduct G S p := by
  unfold greenPointFibreProduct
  apply Finset.prod_pos
  intro q hq
  apply hPos p q
  intro h
  subst q
  exact hp hq

/-- Faltings's actual multiplicative GREEN FACTOR recurrence for
point insertion, derived by exponentiating the already checked
pair potential and using the source's G(p,q)>0 off diagonal. -/
theorem reducedGreenProductScale_insert
    (G : P → P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (hPos : ∀ p q, p ≠ q → 0 < G p q)
    (S : Finset P) (p : P) (hp : p ∉ S) :
    reducedGreenProductScale G (insert p S) =
      reducedGreenProductScale G S * greenPointFibreProduct G S p := by
  have hLogSym : ∀ p q, Real.log (G p q) = Real.log (G q p) :=
    fun p q => congrArg Real.log (hSym p q)
  have h0 := reducedGreenNormScale_insert
    (fun p q => Real.log (G p q)) hLogSym S p hp
  have hprod :
      Real.exp (∑ q ∈ S, Real.log (G p q)) =
        ∏ q ∈ S, G p q := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro q hq
    apply Real.exp_log
    apply hPos p q
    intro hpq
    subst q
    exact hp hq
  unfold reducedGreenProductScale greenPointFibreProduct
  rw [hprod] at h0
  exact h0

/-- The positivity of the full metric is derived from the exponential
pair formula and a chosen positive global initial normalization. -/
theorem reducedGreenProductScale_with_base_pos
    (G : P → P → ℝ) (S : Finset P)
    (base : ℝ) (hbase : 0 < base) :
    0 < base * reducedGreenProductScale G S :=
  mul_pos hbase (reducedGreenProductScale_pos G S)

/-- Normalization uniqueness: ANY positive scalar assignment on
reduced finite divisors satisfying the source's point-GREEN product
recurrence must be one common multiple of the explicit construction.
There is no assumption that a determinant-line insertion is an isometry. -/
theorem reducedGreenProductScale_unique
    (G : P → P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (hPos : ∀ p q, p ≠ q → 0 < G p q)
    (F : Finset P → ℝ) (base : ℝ)
    (hEmpty : F ∅ = base)
    (hInsert : ∀ S p, p ∉ S →
      F (insert p S) = F S * greenPointFibreProduct G S p)
    (S : Finset P) :
    F S = base * reducedGreenProductScale G S := by
  induction S using Finset.induction with
  | empty =>
      simpa using hEmpty
  | @insert p S hp ih =>
      rw [hInsert S p hp, ih, reducedGreenProductScale_insert G hSym hPos S p hp]
      ring

/-- At two distinct points, the constructed metric scale is literally
G(p,q), establishing the first nontrivial Green normalization rather
than merely an unspecified positive constant. -/
theorem reducedGreenProductScale_pair
    (G : P → P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (hPos : ∀ p q, p ≠ q → 0 < G p q)
    (p q : P) (hpq : p ≠ q) :
    reducedGreenProductScale G (insert p {q}) = G p q := by
  have hp : p ∉ ({q} : Finset P) := by simp [hpq]
  have hq0 : q ∉ (∅ : Finset P) := by simp
  have hq : reducedGreenProductScale G ({q} : Finset P) = 1 := by
    have hz := reducedGreenProductScale_insert G hSym hPos
      (∅ : Finset P) q hq0
    simpa [greenPointFibreProduct] using hz
  have hi := reducedGreenProductScale_insert G hSym hPos
    ({q} : Finset P) p hp
  simpa [greenPointFibreProduct, hq] using hi

end ArithCoh.Faltings.Calculus
