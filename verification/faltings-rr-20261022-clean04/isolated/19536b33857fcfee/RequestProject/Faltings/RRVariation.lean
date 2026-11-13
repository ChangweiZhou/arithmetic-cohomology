import RequestProject.Faltings.SharedGraph
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faltings 1984, Theorem 3: the numerical Riemann--Roch variation

The 1984 proof reduces global arithmetic Riemann--Roch to increments
under finite vertical divisors, horizontal sections, and infinite fibres.
Here the numerical bilinear algebra is formalized for an additive divisor
group with a symmetric biadditive intersection form. Its existence and
identification with actual arithmetic intersection theory are NOT assumed
to be solved by this file.

The results give exact change formulas, the Serre-dual quadratic
symmetry, and an actual graph-model instance from SharedGraph.
The metric and cohomological Euler-characteristic increment remain
geometric input obligations.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

/-- A symmetric biadditive real intersection form, on an additive divisor
group. Requiring biadditivity is strictly weaker than assuming RR. -/
structure AdditiveIntersection (D : Type*) [AddCommGroup D] where
  pair : D → D → ℝ
  add_right : ∀ a b c, pair a (b + c) = pair a b + pair a c
  symm : ∀ a b, pair a b = pair b a

namespace AdditiveIntersection

variable {D : Type*} [AddCommGroup D] (I : AdditiveIntersection D)

theorem add_left (a b c : D) :
    I.pair (a + b) c = I.pair a c + I.pair b c := by
  calc
    I.pair (a + b) c = I.pair c (a + b) := I.symm _ _
    _ = I.pair c a + I.pair c b := I.add_right _ _ _
    _ = I.pair a c + I.pair b c := by rw [I.symm c a, I.symm c b]

theorem zero_right (a : D) : I.pair a 0 = 0 := by
  have h := I.add_right a 0 0
  simp only [add_zero] at h
  linarith

theorem zero_left (a : D) : I.pair 0 a = 0 := by
  rw [I.symm, I.zero_right]

theorem neg_right (a b : D) : I.pair a (-b) = -I.pair a b := by
  have h := I.add_right a b (-b)
  rw [add_neg_cancel, I.zero_right] at h
  linarith

theorem neg_left (a b : D) : I.pair (-a) b = -I.pair a b := by
  rw [I.symm, I.neg_right, I.symm]

theorem sub_right (a b c : D) :
    I.pair a (b - c) = I.pair a b - I.pair a c := by
  simp only [sub_eq_add_neg, I.add_right, I.neg_right]

theorem sub_left (a b c : D) :
    I.pair (a - b) c = I.pair a c - I.pair b c := by
  rw [I.symm, I.sub_right, I.symm c a, I.symm c b]

theorem neg_neg (a b : D) :
    I.pair (-a) (-b) = I.pair a b := by
  rw [I.neg_left, I.neg_right]
  ring

end AdditiveIntersection

/-- The exact quadratic expression on the right-hand side of
Faltings's arithmetic Riemann--Roch formula (1984, Theorem 3). -/
def rrQuadratic {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D) (canonical : D) (chiO : ℝ) (d : D) : ℝ :=
  I.pair d (d - canonical) / 2 + chiO

theorem rrQuadratic_zero {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D) (canonical : D) (chiO : ℝ) :
    rrQuadratic I canonical chiO 0 = chiO := by
  simp [rrQuadratic, I.zero_left]

/-- The finite-divisor insertion increment. This is a derived identity
of the intersection form, not an Euler-characteristic hypothesis. -/
theorem rrQuadratic_add {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D) (canonical : D) (chiO : ℝ) (d e : D) :
    rrQuadratic I canonical chiO (d + e) -
      rrQuadratic I canonical chiO d =
        I.pair d e + I.pair e (e - canonical) / 2 := by
  have hExpanded :
      I.pair (d + e) ((d + e) - canonical) =
        I.pair d (d - canonical) + 2 * I.pair d e +
          I.pair e (e - canonical) := by
    calc
      _ = I.pair (d + e) ((d - canonical) + e) := by congr 1; abel
      _ = I.pair d (d - canonical) + I.pair e (d - canonical) +
            I.pair d e + I.pair e e := by
          rw [I.add_right, I.add_left, I.add_left]
          ring
      _ = _ := by
          rw [I.sub_right e d canonical,
            I.sub_right e e canonical, I.symm e d]
          ring
  unfold rrQuadratic
  rw [hExpanded]
  ring

/-- The right-hand side is invariant under Serre duality
D ↦ K-D. No analytic or sheaf-theoretic duality is asserted here. -/
theorem rrQuadratic_serre_symmetry {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D) (canonical d : D) (chiO : ℝ) :
    rrQuadratic I canonical chiO (canonical - d) =
      rrQuadratic I canonical chiO d := by
  unfold rrQuadratic
  have h1 : (canonical - d) - canonical = -d := by abel
  have h2 : canonical - d = -(d - canonical) := by abel
  rw [h1, h2, I.neg_neg, I.symm]
  
/-- The half-adjunction step, in the exact form used for a finite
vertical component C of Faltings (1984), Theorem 3. -/
theorem rrQuadratic_vertical_step {D : Type*} [AddCommGroup D]
    (I : AdditiveIntersection D) (canonical : D) (chiO : ℝ) (d c : D) :
    rrQuadratic I canonical chiO (d + c) -
      rrQuadratic I canonical chiO d =
      (I.pair c (2 • d + c - canonical)) / 2 := by
  rw [rrQuadratic_add]
  have h : I.pair c (2 • d + c - canonical) =
      2 * I.pair d c + I.pair c (c - canonical) := by
    have hh : (2 • d + c - canonical) = d + d + (c - canonical) := by
      simp only [two_nsmul]
      abel
    rw [hh, I.add_right, I.add_right, I.symm c d]
    ring
  rw [h]
  ring

section GraphInstance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A genuine instance of the numerical intersection interface: the
constructed negative Dirichlet form on the actual finite graph. -/
def graphIntersection (src dst : E → V) (length : E → ℝ) :
    AdditiveIntersection (V → ℝ) where
  pair := verticalIntersection src dst length
  add_right := by
    intro a b c
    simpa only [Pi.add_apply] using
      verticalIntersection_add_right src dst length a b c
  symm := verticalIntersection_symm src dst length

/-- Finite-graph RR insertion is an instance of the general variation
identity; all constants and the canonical vector remain visible. -/
theorem graph_rr_variation (src dst : E → V) (length : E → ℝ)
    (canonical d c : V → ℝ) (chiO : ℝ) :
    rrQuadratic (graphIntersection src dst length) canonical chiO (d + c) -
      rrQuadratic (graphIntersection src dst length) canonical chiO d =
        verticalIntersection src dst length d c +
          verticalIntersection src dst length c (c - canonical) / 2 :=
  rrQuadratic_add (graphIntersection src dst length) canonical chiO d c

/-- Equality in the graph Hodge index is exactly edgewise constancy,
allowing the RR variation to be treated modulo whole-fibre shifts. -/
theorem graph_intersection_kernel (src dst : E → V) (length : E → ℝ)
    (hlength : ∀ e, 0 < length e) (c : V → ℝ) :
    (graphIntersection src dst length).pair c c = 0 ↔
      ∀ e, c (src e) = c (dst e) :=
  verticalIntersection_eq_zero_iff src dst length hlength c

end GraphInstance

end ArithCoh.Faltings

