import RequestProject.Deligne.SymmDeligne

/-!
# Disjoint moving sections exist after twisting; Deligne's symmetry is unique (worker K, K2)

The moving lemma with avoidance on a `P1Cover` (connected base), modelled on D3c's
`exists_section`:

* `avoid_eq`: the section equation for `τ₀ = 1 + s₀(σ)·a` (pure ring identity).
* **`exists_disjoint_mov`**: for a moving section `σ` of `L_w` and any `t`, every `L_{t xᵐ}`,
  `m > N`, has a moving section `τ` with `div τ ∩ div σ = ∅` (`a s₀(σ) + b s₀(τ) = 1`).
* `exists_mov_twist`, **`exists_disjoint_pair`**: for all `w`, `t`, disjoint pairs for
  `(w xⁿ, t xᵐ)`, `n > N₁`, `m > N₂(n)`.
* **`isDeligneSymm_unique_of_mov`**, **`isDeligneSymm_eq_prSymmDeg`**: H3b's uniqueness without the
  disjoint-pair hypothesis on these pairs; there every isomorphism with the symbol property is
  `prSymmDeg`.

General over **any** commutative ring (nontrivial, connected spectrum, as for `MovSec`): no
residue-field condition, no base change. The twist is necessary for the statement with the
definition `IsDeligneSymm`: `MovSec w` is empty when `deg L_w < 0` (`isEmpty_movSec_of_degL_neg`,
so `IsDeligneSymm w t` holds for every `f`), and (informally, not formalized) for
`L_w = L_t = 𝒪(P)` on a curve of genus `≥ 1` the only normalized section is the same for both.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R}

/-- The value of `xU` in `A₀₁`. -/
lemma xU_val : ((C.xU : C.A01ˣ) : C.A01) = C.ρ0 C.x0 := rfl

/-- **The section equation for the avoiding section** `τ₀ = 1 + s₀ a`, `τ₁ = 1 + y(c(1−c') + (1+yc)g)`,
from `σ`'s equation, `T⁻¹ = c' + (1+yc) q` mod `1 + yc` and the `H¹` lift `(a, g)`. -/
lemma avoid_eq {w t : C.A01ˣ} {s0 : C.A0} {c : C.A1} (hσ : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c))
    (k : ℕ) {c' : C.A1} {q : C.A01}
    (hcq : (↑(t * C.xU ^ (k + 1))⁻¹ : C.A01) = C.ρ1 c' + C.ρ1 (1 + C.y1 * c) * q)
    {a : C.A0} {g : C.A1}
    (hag : ↑(t * w⁻¹) * C.ρ0 C.x0 ^ k * C.ρ1 g - C.ρ0 a =
      (↑w⁻¹ : C.A01) * (1 - ↑t * C.ρ0 C.x0 ^ (k + 1) * (1 + C.ρ1 (C.y1 * c) * q))) :
    C.ρ0 (1 + s0 * a) =
      ↑(t * C.xU ^ (k + 1)) * C.ρ1 (1 + C.y1 * (c * (1 - c') + (1 + C.y1 * c) * g)) := by
  have h5 : (↑w : C.A01) * ↑w⁻¹ = 1 := Units.mul_inv w
  have h6 : (↑(t * C.xU ^ (k + 1)) : C.A01) * ↑(t * C.xU ^ (k + 1))⁻¹ = 1 := Units.mul_inv _
  have h4 := C.hxy
  have hTv : (↑(t * C.xU ^ (k + 1)) : C.A01) = ↑t * C.ρ0 C.x0 ^ (k + 1) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, xU_val]
  rw [hTv] at h6 ⊢
  rw [Units.val_mul] at hag
  simp only [map_add, map_one, map_mul, map_sub] at hσ hcq hag ⊢
  set T := (↑t : C.A01) * C.ρ0 C.x0 ^ (k + 1)
  set Ti := (↑(t * C.xU ^ (k + 1))⁻¹ : C.A01)
  linear_combination (C.ρ0 a) * hσ
    - (1 + C.ρ1 C.y1 * C.ρ1 c) * ↑w * hag
    + ((1 + C.ρ1 C.y1 * C.ρ1 c) * ↑t * C.ρ0 C.x0 ^ k * C.ρ1 g
      - (1 + C.ρ1 C.y1 * C.ρ1 c) * (1 - T * (1 + C.ρ1 C.y1 * C.ρ1 c * q))) * h5
    - ↑t * C.ρ0 C.x0 ^ k * (1 + C.ρ1 C.y1 * C.ρ1 c) * C.ρ1 g * h4
    + C.ρ1 C.y1 * C.ρ1 c * h6
    - T * C.ρ1 C.y1 * C.ρ1 c * hcq

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- No moving section of a bundle of negative degree (`degL_mov`); then `IsDeligneSymm` is
vacuous. -/
theorem isEmpty_movSec_of_degL_neg {w : C.A01ˣ} (h : C.degL w < 0) : IsEmpty (C.MovSec w) :=
  ⟨fun σ => by have := degL_mov σ; omega⟩

/-- **Moving lemma with avoidance**: for a moving section `σ` of `L_w` and any `L_t`, there is
`N` such that for every `m > N`, `L_t(mE) = L_{t xᵐ}` has a moving section `τ` whose divisor is
disjoint from `div σ` (`a s₀(σ) + b s₀(τ) = 1`). The section is `τ₀ = 1 + s₀(σ)·a`: it is `1` on
`div σ` and on `E`, obtained from `H¹(L_{t w⁻¹}((m−1)E)) = 0` (`h1_twist_vanish`) and
`A₁/(1+yc) ≅ A₀₁/(1+yc)` (`surj_mod`). Any commutative ring: no residue fields, no base change. -/
theorem exists_disjoint_mov {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ) :
    ∃ N : ℕ, ∀ m, N < m → ∃ (τ : C.MovSec (t * C.xU ^ m)) (a b : C.A0),
      a * σ.s0 + b * τ.s0 = 1 := by
  obtain ⟨N, hN⟩ := exists_matrix_bound (C.bm' (t * w⁻¹))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c', q, hcq⟩ := C.surj_mod σ.c (↑(t * C.xU ^ (k + 1))⁻¹)
  obtain ⟨a, g, hag⟩ := C.h1_twist_vanish (t * w⁻¹) hN k (by omega)
    (↑w⁻¹ * (1 - ↑t * C.ρ0 C.x0 ^ (k + 1) * (1 + C.ρ1 (C.y1 * σ.c) * q)))
  exact ⟨MovSec.ofEq C _ (avoid_eq σ.hs k hcq hag.symm), -a, 1, by
    show -a * σ.s0 + 1 * (1 + σ.s0 * a) = 1
    ring⟩

/-- A moving section of `L_{w xⁿ}` for all large `n` (D3c's `exists_section`, as a `MovSec`). -/
theorem exists_mov_twist (w : C.A01ˣ) : ∃ N : ℕ, ∀ n, N < n → Nonempty (C.MovSec (w * C.xU ^ n)) := by
  obtain ⟨N, hN⟩ := C.exists_section w
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨s0, c, hs⟩ := hN n hn
  refine ⟨MovSec.ofEq C _ (s0 := s0) (c := c) ?_⟩
  rw [hs, Units.val_mul, Units.val_pow_eq_pow_val, xU_val]

/-- **Disjoint pairs exist after twisting**: for all `w`, `t` there is `N₁` such that for every
`n > N₁` there is `N₂` with: for every `m > N₂`, `L_{w xⁿ}` and `L_{t xᵐ}` have moving sections
with disjoint divisors. -/
theorem exists_disjoint_pair (w t : C.A01ˣ) : ∃ N₁ : ℕ, ∀ n, N₁ < n → ∃ N₂ : ℕ, ∀ m, N₂ < m →
    ∃ (σ : C.MovSec (w * C.xU ^ n)) (τ : C.MovSec (t * C.xU ^ m)) (a b : C.A0),
      a * σ.s0 + b * τ.s0 = 1 := by
  obtain ⟨N₁, h₁⟩ := exists_mov_twist (C := C) w
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨σ⟩ := h₁ n hn
  obtain ⟨N₂, h₂⟩ := exists_disjoint_mov σ t
  exact ⟨N₂, fun m hm => let ⟨τ, a, b, h⟩ := h₂ m hm; ⟨σ, τ, a, b, h⟩⟩

/-- **Deligne's symmetry is unique** on `⟨L_w, L_{t xᵐ}⟩` for every `w` with a moving section and
all large `m`: unconditional (no disjoint pair assumed). -/
theorem isDeligneSymm_unique_of_mov {w : C.A01ˣ} (σ : C.MovSec w) (t : C.A01ˣ) :
    ∃ N : ℕ, ∀ m, N < m → ∀ f g : C.pr w (t * C.xU ^ m) ≃ₗ[R] C.pr (t * C.xU ^ m) w,
      C.IsDeligneSymm w (t * C.xU ^ m) f → C.IsDeligneSymm w (t * C.xU ^ m) g → f = g := by
  obtain ⟨N, hN⟩ := exists_disjoint_mov σ t
  refine ⟨N, fun m hm f g hf hg => ?_⟩
  obtain ⟨τ, a, b, hab⟩ := hN m hm
  exact isDeligneSymm_unique hf hg σ τ hab

/-- **Deligne's symmetry is unique** on `⟨L_{w xⁿ}, L_{t xᵐ}⟩` for `n > N₁`, `m > N₂(n)`, for all
`w`, `t`; with `prSymmDeg_isDeligneSymm` it **is** `prSymmDeg`. -/
theorem isDeligneSymm_eq_prSymmDeg (w t : C.A01ˣ) : ∃ N₁ : ℕ, ∀ n, N₁ < n → ∃ N₂ : ℕ, ∀ m, N₂ < m →
    ∀ f : C.pr (w * C.xU ^ n) (t * C.xU ^ m) ≃ₗ[R] C.pr (t * C.xU ^ m) (w * C.xU ^ n),
      C.IsDeligneSymm _ _ f → f = C.prSymmDeg (w * C.xU ^ n) (t * C.xU ^ m) := by
  obtain ⟨N₁, h₁⟩ := exists_disjoint_pair (C := C) w t
  refine ⟨N₁, fun n hn => ?_⟩
  obtain ⟨N₂, h₂⟩ := h₁ n hn
  refine ⟨N₂, fun m hm f hf => ?_⟩
  obtain ⟨σ, τ, a, b, hab⟩ := h₂ m hm
  exact isDeligneSymm_unique hf (prSymmDeg_isDeligneSymm _ _) σ τ hab

end ArithCoh.Deligne.P1Cover
