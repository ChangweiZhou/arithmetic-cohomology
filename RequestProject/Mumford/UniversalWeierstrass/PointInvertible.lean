import RequestProject.Mumford.UniversalWeierstrass.PointBundle
import RequestProject.Mumford.UniversalWeierstrass.C2Weights
import RequestProject.Mumford.UniversalWeierstrass.DivisorZ

/-!
# `𝒪(O − Q)` is a line bundle when `Q` is a smooth point: `m_Q` is invertible

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §28 and the committed receipt.

For `Q = (x₀, 0)` the Weierstrass equation gives `y (y + a₁x + a₃) = (x − x₀) g(x)`
(`y_mul_eq`).
* `mQ_eq_span`: `m_Q = (x − x₀, y)`.
* `mQ_mul_JQ`: if `u = ∂F/∂y(Q) = a₁x₀ + a₃` is a unit (`Q` is a smooth point of every fibre),
  then `m_Q · J_Q = (x − x₀)`. Here `J_Q = (x − x₀, y + a₁x + a₃)` is the ideal of
  `−Q = (x₀, −a₁x₀ − a₃)`.
* `x − x₀` is a non-zero-divisor (`monicPolar_x_sub`).

So `m_Q` is an invertible ideal, `𝒪(O − Q)` is a line bundle, and
`𝒪(−Q) ⊗ 𝒪(−(−Q)) ≅ 𝒪(−2O)` via `x − x₀`. That is, `𝒪(P − O) ≅ 𝒪(O − Q)` for `P = −Q`.

Without `IsUnit u`, `m_Q` can fail to be invertible on fibres where `Q` is the node. The
cohomology computed in `PointBundle.lean` is then that of a rank-one torsion-free sheaf.
-/

open Polynomial
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **The Weierstrass equation in `O(D₊Z)`.** -/
lemma weqZ : yZ W ^ 2 + cZ W W.a₁ * xZ W * yZ W + cZ W W.a₃ * yZ W =
    xZ W ^ 3 + cZ W W.a₂ * xZ W ^ 2 + cZ W W.a₄ * xZ W + cZ W W.a₆ := by
  apply resZ_injective W
  have h := ov_relation W
  simp only [map_add, map_mul, map_pow, resZ_xZ, resZ_yZ, resZ_cZ]
  linear_combination -h

variable (x₀ : k) (hQ : (0 : k) ^ 2 + W.a₁ * x₀ * 0 + W.a₃ * 0 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

/-- The cofactor `g(x) = (x³ + a₂x² + a₄x + a₆)/(x − x₀)`. -/
def gQ : ZRing W := xZ W ^ 2 + cZ W (x₀ + W.a₂) * xZ W + cZ W (x₀ ^ 2 + W.a₂ * x₀ + W.a₄)

include hQ in
/-- **`y (y + a₁x + a₃) = (x − x₀) g(x)`.** -/
lemma y_mul_eq : yZ W * (yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃) = (xZ W - cZ W x₀) * gQ W x₀ := by
  have hw := weqZ W
  have hc : cZ W W.a₆ = -(cZ W x₀ ^ 3 + cZ W W.a₂ * cZ W x₀ ^ 2 + cZ W W.a₄ * cZ W x₀) := by
    simp only [cZ, ← map_pow, ← map_mul, ← map_add, ← map_neg]
    congr 1; linear_combination -hQ
  simp only [gQ, cZ, map_add, map_mul, map_pow] at hc ⊢
  linear_combination hw + hc

lemma evQ_xZ : evQ W x₀ 0 hQ (xZ W) = x₀ := evQ_x W x₀ 0 hQ
lemma evQ_yZ : evQ W x₀ 0 hQ (yZ W) = 0 := evQ_y W x₀ 0 hQ

/-- **`m_Q = (x − x₀, y)`.** -/
theorem mQ_eq_span : mQ W x₀ 0 hQ = Ideal.span {xZ W - cZ W x₀, yZ W} := by
  set I := Ideal.span {xZ W - cZ W x₀, yZ W}
  apply le_antisymm
  · intro f hf
    have key : (Ideal.Quotient.mk I).comp (RingHom.id _) =
        (Ideal.Quotient.mk I).comp ((algebraMap k (ZRing W)).comp (evQ W x₀ 0 hQ)) := by
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, RingHom.id_apply, AdjoinRoot.of]
          have : evQ W x₀ 0 hQ (algebraMap k (ZRing W) c) = c := evQ_algebraMap W x₀ 0 hQ c
          rw [show (AdjoinRoot.mk (zPoly W)) (C (C c)) = algebraMap k (ZRing W) c from rfl, this]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          rw [show (AdjoinRoot.of (zPoly W)) X = yZ W from rfl, evQ_yZ, map_zero, map_zero,
            Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [show AdjoinRoot.root (zPoly W) = xZ W from rfl, evQ_xZ, Ideal.Quotient.eq]
        exact Ideal.subset_span (by simp [cZ])
    have := congrArg (fun φ => φ f) key
    simp only [RingHom.comp_apply, RingHom.id_apply] at this
    rw [show evQ W x₀ 0 hQ f = 0 from hf, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · show evQ W x₀ 0 hQ _ = 0
      rw [map_sub, evQ_xZ, evQ_algebraMap, sub_self]
    · exact evQ_yZ W x₀ hQ

/-- The ideal `J_Q = (x − x₀, y + a₁x + a₃)` of `−Q`. -/
def JQ : Ideal (ZRing W) := Ideal.span {xZ W - cZ W x₀, yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃}

/-- **`m_Q · J_Q = (x − x₀)`** when `∂F/∂y(Q) = a₁x₀ + a₃` is a unit. -/
theorem mQ_mul_JQ (hu : IsUnit (W.a₁ * x₀ + W.a₃)) :
    mQ W x₀ 0 hQ * JQ W x₀ = Ideal.span {xZ W - cZ W x₀} := by
  rw [mQ_eq_span, JQ, Ideal.span_mul_span']
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨xZ W - cZ W x₀, by ring⟩
    · exact ⟨yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃, by ring⟩
    · exact ⟨yZ W, by ring⟩
    · exact ⟨gQ W x₀, by beta_reduce; rw [y_mul_eq W x₀ hQ]; ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    set J := Ideal.span (({xZ W - cZ W x₀, yZ W} : Set (ZRing W)) *
      ({xZ W - cZ W x₀, yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃} : Set (ZRing W)))
    have m : ∀ a ∈ ({xZ W - cZ W x₀, yZ W} : Set (ZRing W)),
        ∀ b ∈ ({xZ W - cZ W x₀, yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃} : Set (ZRing W)), a * b ∈ J :=
      fun a ha b hb => Ideal.subset_span (Set.mul_mem_mul ha hb)
    have h1 := m (xZ W - cZ W x₀) (by simp) (yZ W + cZ W W.a₁ * xZ W + cZ W W.a₃) (by simp)
    have h2 := m (yZ W) (by simp) (xZ W - cZ W x₀) (by simp)
    have h3 := m (xZ W - cZ W x₀) (by simp) (xZ W - cZ W x₀) (by simp)
    have hcomb : cZ W (W.a₁ * x₀ + W.a₃) * (xZ W - cZ W x₀) ∈ J := by
      have := J.sub_mem (J.sub_mem h1 h2) (J.mul_mem_left (cZ W W.a₁) h3)
      convert this using 1
      simp only [cZ, map_add, map_mul]; ring
    obtain ⟨v, hv⟩ := hu
    have := J.mul_mem_left (cZ W ↑v⁻¹) hcomb
    convert this using 1
    rw [← mul_assoc, ← map_mul, ← hv, Units.inv_mul, map_one, one_mul]

/-- `x − x₀` has a monic polar part of order `2`, so it is a non-zero-divisor
(`MonicPolar.mul_eq_zero`). -/
lemma monicPolar_x_sub : MonicPolar (xZ W - cZ W x₀) 2 := by
  have hx : resZ W (xZ W) = ovBasis W (0, 1) := by
    rw [resZ_xZ, ovBasis_apply, ovY_zero]; simp
  have h1 : resZ W (cZ W x₀) = x₀ • ovBasis W (0, 0) := by
    rw [resZ_cZ, ovBasis_apply, ovY_zero, Algebra.algebraMap_eq_smul_one]; simp
  refine ⟨?_, ?_, le_refl 2⟩
  · rw [map_sub, hx, h1]
    exact sub_mem (basis_mem_Fil _ (by simp [wt])) (Submodule.smul_mem _ _ (basis_mem_Fil _ (by simp [wt])))
  · rw [map_sub, hx, h1, map_sub, map_smul, lc_apply, lc_apply,
      show wtIdx ((2 : ℕ) : ℤ) = ((0 : ℤ), (1 : Fin 3)) by
        have h := wtIdx_wt ((0 : ℤ), (1 : Fin 3)); simpa [wt] using h,
      Module.Basis.repr_self, Module.Basis.repr_self]
    simp

/-- **On the universal pointed curve `WQ`, `Q` is smooth and `m_Q` is invertible.** -/
theorem WQ_mQ_invertible :
    mQ WQ (MvPolynomial.X 3) 0 WQ_point * JQ WQ (MvPolynomial.X 3) =
      Ideal.span {xZ WQ - cZ WQ (MvPolynomial.X 3)} :=
  mQ_mul_JQ WQ _ WQ_point (by simp only [WQ]; ring_nf; exact isUnit_one)

end ArithCoh.UniversalWeierstrass
