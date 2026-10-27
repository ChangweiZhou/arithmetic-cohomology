import RequestProject.Mumford.UniversalWeierstrass.PointInvertible

/-!
# An affine section `Q = (x₀, y₀)`: the ideal `m_Q = (x − x₀, y − y₀)`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

The general-`y₀` version of `PointInvertible.lean` (which treats `y₀ = 0`), in the namespace
`PtY`. The Weierstrass equation gives `(y − y₀)(y + y₀ + a₁x + a₃) = (x − x₀)(g(x) − a₁y₀)`
(`y_mul_eq`), and `m_Q = (x − x₀, y − y₀)` (`mQ_eq_span`).
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass.PtY

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x₀ y₀ : k)
  (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

/-- The cofactor `g(x) − a₁y₀`, `g(x) = x² + (x₀ + a₂)x + (x₀² + a₂x₀ + a₄)`. -/
def gQ : ZRing W :=
  xZ W ^ 2 + cZ W (x₀ + W.a₂) * xZ W + cZ W (x₀ ^ 2 + W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)

include hQ in
/-- **`(y − y₀)(y + y₀ + a₁x + a₃) = (x − x₀)(g(x) − a₁y₀)`.** -/
lemma y_mul_eq : (yZ W - cZ W y₀) * (yZ W + cZ W y₀ + cZ W W.a₁ * xZ W + cZ W W.a₃) =
    (xZ W - cZ W x₀) * gQ W x₀ y₀ := by
  have hw := weqZ W
  have hc : cZ W W.a₆ = cZ W y₀ ^ 2 + cZ W W.a₁ * cZ W x₀ * cZ W y₀ + cZ W W.a₃ * cZ W y₀ -
      (cZ W x₀ ^ 3 + cZ W W.a₂ * cZ W x₀ ^ 2 + cZ W W.a₄ * cZ W x₀) := by
    simp only [cZ, ← map_pow, ← map_mul, ← map_add, ← map_sub]
    congr 1; linear_combination -hQ
  simp only [gQ, cZ, map_add, map_mul, map_pow, map_sub] at hc ⊢
  linear_combination hw + hc

lemma evQ_xZ : evQ W x₀ y₀ hQ (xZ W) = x₀ := evQ_x W x₀ y₀ hQ
lemma evQ_yZ : evQ W x₀ y₀ hQ (yZ W) = y₀ := evQ_y W x₀ y₀ hQ

/-- **`m_Q = (x − x₀, y − y₀)`.** -/
theorem mQ_eq_span : mQ W x₀ y₀ hQ = Ideal.span {xZ W - cZ W x₀, yZ W - cZ W y₀} := by
  set I := Ideal.span {xZ W - cZ W x₀, yZ W - cZ W y₀}
  apply le_antisymm
  · intro f hf
    have key : (Ideal.Quotient.mk I).comp (RingHom.id _) =
        (Ideal.Quotient.mk I).comp ((algebraMap k (ZRing W)).comp (evQ W x₀ y₀ hQ)) := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.of]
          have : evQ W x₀ y₀ hQ (algebraMap k (ZRing W) c) = c := evQ_algebraMap W x₀ y₀ hQ c
          rw [show (AdjoinRoot.mk (zPoly W)) (C (C c)) = algebraMap k (ZRing W) c from rfl, this]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          rw [show (AdjoinRoot.of (zPoly W)) X = yZ W from rfl, evQ_yZ, Ideal.Quotient.eq]
          exact Ideal.subset_span (by simp [cZ])
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [show AdjoinRoot.root (zPoly W) = xZ W from rfl, evQ_xZ, Ideal.Quotient.eq]
        exact Ideal.subset_span (by simp [cZ])
    have := congrArg (fun φ => φ f) key
    simp only [RingHom.comp_apply, RingHom.id_apply] at this
    rw [show evQ W x₀ y₀ hQ f = 0 from hf, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · show evQ W x₀ y₀ hQ _ = 0
      rw [map_sub, evQ_xZ, evQ_algebraMap, sub_self]
    · show evQ W x₀ y₀ hQ _ = 0
      rw [map_sub, evQ_yZ, evQ_algebraMap, sub_self]

end ArithCoh.UniversalWeierstrass.PtY
