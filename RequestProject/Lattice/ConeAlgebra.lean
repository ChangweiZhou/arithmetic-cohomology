module

public import Mathlib

/-!
# Sign and homotopy identities for the integral-to-Dolbeault cone (C.06, C.08, C.09)

These are the purely algebraic parts of Lemmas C.06, C.08 and C.09, stated for arbitrary abelian
groups. The Fréchet, current, and locally compact topologies play no role in them.

* **C.06.** For a chain map `u : P → D` between two-term complexes, the cone differentials
  `δ⁰ a = (d_P a, -u⁰ a)` and `δ¹ (c, α) = u¹ c + ∂̄ α` satisfy `δ¹ δ⁰ = 0`, and a homotopy
  `u' - u = d_D h + h d_P` gives an isomorphism of cones `(c, α) ↦ (c, α - h c)`.
* **C.08.** The dual differentials `Δ⁰ T = (λ₁ T, -∂̄ T)` and `Δ¹ (χ, S) = -χ ∘ d_P + λ₀ S`
  are adjoint to `δ` with the sign `(-1)^{deg x}`, and `Δ¹ Δ⁰ = 0`.
* **C.09.** The quotient complex `A₀ → A₀ ⊕ A₁ → A₁` is contracted by `h¹ (y, z) = y`,
  `h² z = (0, z)`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

section Cone

variable {P0 P1 D0 D1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup D0]
  [AddCommGroup D1]

/-- The cone differential `δ⁰ a = (d_P a, -u⁰ a)`. -/
def coneD0 (dP : P0 →+ P1) (u0 : P0 →+ D0) (a : P0) : P1 × D0 := (dP a, -u0 a)

/-- The cone differential `δ¹ (c, α) = u¹ c + ∂̄ α`. -/
def coneD1 (u1 : P1 →+ D1) (dbar : D0 →+ D1) (x : P1 × D0) : D1 := u1 x.1 + dbar x.2

/-- **C.06 (the cone is a complex).** If `u` is a chain map, `δ¹ δ⁰ = 0`. -/
theorem coneD1_coneD0 (dP : P0 →+ P1) (dbar : D0 →+ D1) (u0 : P0 →+ D0) (u1 : P1 →+ D1)
    (hu : ∀ a, u1 (dP a) = dbar (u0 a)) (a : P0) :
    coneD1 u1 dbar (coneD0 dP u0 a) = 0 := by
  simp [coneD0, coneD1, hu]

/-- The comparison map `(c, α) ↦ (c, α - h c)` in degree one. -/
def coneCompare (h : P1 →+ D0) (x : P1 × D0) : P1 × D0 := (x.1, x.2 - h x.1)

/-- **C.06 (comparison homotopies).** If `u'⁰ - u⁰ = h d_P` and `u'¹ - u¹ = ∂̄ h`, then
`(id, (c, α) ↦ (c, α - h c), id)` is a chain map from the cone of `u` to the cone of `u'`, and
the map built from `-h` is its inverse. -/
theorem coneCompare_chain (dP : P0 →+ P1) (dbar : D0 →+ D1) (u0 u0' : P0 →+ D0)
    (u1 u1' : P1 →+ D1) (h : P1 →+ D0) (h0 : ∀ a, u0' a - u0 a = h (dP a))
    (h1 : ∀ c, u1' c - u1 c = dbar (h c)) :
    (∀ a, coneCompare h (coneD0 dP u0 a) = coneD0 dP u0' a) ∧
    (∀ x, coneD1 u1' dbar (coneCompare h x) = coneD1 u1 dbar x) ∧
    (∀ x, coneCompare (-h) (coneCompare h x) = x) ∧
    (∀ x, coneCompare h (coneCompare (-h) x) = x) := by
  refine ⟨fun a => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [coneCompare, coneD0, Prod.mk.injEq, true_and]
    have := h0 a
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  · simp only [coneD1, coneCompare, map_sub]
    have := h1 x.1
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  · simp [coneCompare]
  · simp [coneCompare]

end Cone

section Adjoint

variable {P0 P1 D0 D1 T0 T1 G : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup D0]
  [AddCommGroup D1] [AddCommGroup T0] [AddCommGroup T1] [AddCommGroup G]

/-- The dual differential `Δ⁰ T = (λ₁ T, -∂̄ T)`, where `λ₁(T)(c) = ⟨u¹ c, T⟩`. -/
def dualD0 (u1 : P1 →+ D1) (pair1 : D1 →+ T0 →+ G) (dbarT : T0 →+ T1) (T : T0) :
    (P1 →+ G) × T1 :=
  ((pair1.flip T).comp u1, -dbarT T)

/-- The dual differential `Δ¹ (χ, S)(a) = -χ(d_P a) + ⟨u⁰ a, S⟩`. -/
def dualD1 (dP : P0 →+ P1) (u0 : P0 →+ D0) (pair0 : D0 →+ T1 →+ G)
    (y : (P1 →+ G) × T1) : P0 →+ G :=
  -(y.1.comp dP) + (pair0.flip y.2).comp u0

/-- The middle pairing `⟨(c, α), (χ, S)⟩ = χ(c) + ⟨α, S⟩`. -/
def midPair (pair0 : D0 →+ T1 →+ G) (x : P1 × D0) (y : (P1 →+ G) × T1) : G :=
  y.1 x.1 + pair0 x.2 y.2

/-- **C.08 (chain adjointness).** With Stokes' formula `⟨∂̄ α, T⟩ + ⟨α, ∂̄ T⟩ = 0` and a chain
map `u`:
* in degree `0`: `⟨δ⁰ a, y⟩ + ⟨a, Δ¹ y⟩ = 0`;
* in degree `1`: `⟨δ¹ x, T⟩ - ⟨x, Δ⁰ T⟩ = 0`;
* `Δ¹ Δ⁰ = 0`. -/
theorem chain_adjoint (dP : P0 →+ P1) (dbar : D0 →+ D1) (dbarT : T0 →+ T1)
    (u0 : P0 →+ D0) (u1 : P1 →+ D1) (pair0 : D0 →+ T1 →+ G) (pair1 : D1 →+ T0 →+ G)
    (hu : ∀ a, u1 (dP a) = dbar (u0 a))
    (stokes : ∀ α T, pair1 (dbar α) T + pair0 α (dbarT T) = 0) :
    (∀ a y, midPair pair0 (coneD0 dP u0 a) y + dualD1 dP u0 pair0 y a = 0) ∧
    (∀ x T, pair1 (coneD1 u1 dbar x) T - midPair pair0 x (dualD0 u1 pair1 dbarT T) = 0) ∧
    (∀ T, dualD1 dP u0 pair0 (dualD0 u1 pair1 dbarT T) = 0) := by
  refine ⟨fun a y => ?_, fun x T => ?_, fun T => ?_⟩
  · simp only [midPair, coneD0, dualD1, map_neg, AddMonoidHom.neg_apply, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.flip_apply]
    abel
  · simp only [coneD1, midPair, dualD0, map_add, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.flip_apply, map_neg]
    refine Eq.trans ?_ (stokes x.2 T)
    abel
  · ext a
    simp only [dualD1, dualD0, AddMonoidHom.add_apply, AddMonoidHom.neg_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, map_neg, AddMonoidHom.zero_apply, hu]
    have := stokes (u0 a) T
    rw [← neg_add, this, neg_zero]

end Adjoint

section Contraction

variable {A0 A1 : Type*} [AddCommGroup A0] [AddCommGroup A1]

/-- **C.09 (explicit quotient contraction).** For the complex
`A₀ → A₀ ⊕ A₁ → A₁`, `x ↦ (x, -d x)`, `(y, z) ↦ d y + z`, the maps `h¹ (y, z) = y` and
`h² z = (0, z)` satisfy `h¹ d⁰ = id`, `d⁰ h¹ + h² d¹ = id` and `d¹ h² = id`; in particular the
complex is exact. -/
theorem torus_contraction (d : A0 →+ A1) :
    (∀ x : A0, ((x, -d x) : A0 × A1).1 = x) ∧
    (∀ p : A0 × A1, ((p.1, -d p.1) : A0 × A1) + ((0, d p.1 + p.2) : A0 × A1) = p) ∧
    (∀ z : A1, d (0 : A0) + z = z) ∧
    (∀ x : A0, d x + -d x = 0) ∧
    (∀ p : A0 × A1, d p.1 + p.2 = 0 → ∃ x : A0, ((x, -d x) : A0 × A1) = p) := by
  refine ⟨fun x => rfl, fun p => ?_, fun z => by simp, fun x => by simp, fun p hp => ?_⟩
  · ext <;> simp
  · refine ⟨p.1, ?_⟩
    ext
    · rfl
    · simp only
      rw [eq_neg_of_add_eq_zero_right hp]

end Contraction

end ArithCoh
