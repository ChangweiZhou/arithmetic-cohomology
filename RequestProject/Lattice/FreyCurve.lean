module

public import Mathlib

/-!
# The Frey quartic: canonical divisor, kernel construction and stability (Frey.01–Frey.03)

* **Frey.01**: the curve `z⁴ = f(x) = x(x-a)(x+b)` is smooth in the affine chart and at the
  unique point at infinity; its genus is `3` (Riemann–Hurwitz); the valuation computation at
  infinity gives `ord η = 4`; the six bicanonical monomials are independent (no conic contains
  the quartic), and Riemann–Roch gives `h⁰(2K) = 6`.
* **Frey.02**: the local structure of the divisor kernel `F_t = ker(O² → O_D)`: it is free on
  `(τ, 0), (t̃, 1)`, and changing the lift changes the basis by a unipotent matrix whose entry is
  the Čech difference `(t̃ - t̃')/τ`.
* **Frey.03**: the combinatorics of the stability classification: forced zeros and the maximal
  multiplicity `m(t)` of a branch tuple.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ArithCoh

/-! ## Frey.01 -/

/-- The branch polynomial `f(x) = x(x-a)(x+b)`. -/
def freyF {K : Type*} [CommRing K] (a b : K) : K[X] := X * (X - C a) * (X + C b)

/-- **Frey.01 (smoothness of the affine chart).** If `a, b, a + b` are nonzero, then `f` and `f'`
have no common root; hence the affine curve `z⁴ = f(x)` has no singular point (a singular point
would need `z = 0` and `f(x) = f'(x) = 0`). -/
theorem frey_affine_smooth {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (x : K) :
    ¬ ((freyF a b).eval x = 0 ∧ (derivative (freyF a b)).eval x = 0) := by
  rintro ⟨h1, h2⟩
  simp only [freyF, eval_mul, eval_sub, eval_add, eval_X, eval_C, mul_eq_zero] at h1
  simp only [freyF, derivative_mul, derivative_X, derivative_sub, derivative_add, derivative_C,
    sub_zero, add_zero, one_mul, mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C] at h2
  rcases h1 with (h | h) | h
  · subst h
    apply mul_ne_zero ha hb
    linear_combination -h2
  · have : x = a := sub_eq_zero.1 h
    subst this
    apply mul_ne_zero ha hab
    linear_combination h2
  · have : x = -b := eq_neg_of_add_eq_zero_left h
    subst this
    apply mul_ne_zero hb hab
    linear_combination h2

/-- **Frey.01 (smoothness at infinity).** In the plane model `Z⁴ = Y X (X - aY)(X + bY)`, at the
point `[1 : 0 : 0]` the partial derivative with respect to `Y` of `Y X (X - aY)(X + bY)` is
nonzero: in the chart `X = 1` it is the derivative at `0` of `Y(1 - aY)(1 + bY)`, which is `1`. -/
theorem frey_smooth_at_infinity {K : Type*} [CommRing K] (a b : K) :
    (derivative (X * (1 - C a * X) * (1 + C b * X))).eval 0 = 1 := by
  simp [derivative_mul]

/-- **Frey.01 (genus).** Riemann–Hurwitz for the degree-four cyclic cover `z⁴ = f(x)` of `ℙ¹`,
totally ramified over the four branch points `0, a, -b, ∞`:
`2g - 2 = 4(2·0 - 2) + 4(4 - 1)`, so `g = 3`; the canonical degree is `2g - 2 = 4`. -/
theorem frey_genus {g : ℤ} (hRH : 2 * g - 2 = 4 * (2 * 0 - 2) + 4 * (4 - 1)) :
    g = 3 ∧ 2 * g - 2 = 4 := by
  constructor <;> omega

/-- **Frey.01 (orders at infinity).** Let `v` be the valuation at the unique point `P_∞` above
`x = ∞`, where `x` has a pole of order at most `4 = [ℚ(C) : ℚ(x)]`. From `z⁴ = f(x)` one gets
`4 v(z) = 3 v(x)`, hence `v(x) = -4`, `v(z) = -3`, `v(dx) = v(x) - 1 = -5` and
`v(η) = v(dx) - 3 v(z) = 4` for `η = dx/(4z³)`; moreover `div z = P₀ + P_a + P_{-b} - 3P_∞` and
`div s = div z + div η = R` has degree `4 = 2g - 2`. -/
theorem frey_orders_at_infinity {vx vz : ℤ} (hx : vx < 0) (hx4 : -4 ≤ vx)
    (hrel : 4 * vz = 3 * vx) :
    vx = -4 ∧ vz = -3 ∧ (vx - 1) - 3 * vz = 4 ∧ (1 + 1 + 1 + vz) + ((vx - 1) - 3 * vz) = 4 := by
  omega

/-- The bicanonical monomials `1, x, x², z, xz, z²` as a polynomial in `z` over `K[x]`. -/
def bicanonicalCombination {K : Type*} [CommRing K] (c : Fin 6 → K) : K[X][X] :=
  C (C (c 0) + C (c 1) * X + C (c 2) * X ^ 2) + C (C (c 3) + C (c 4) * X) * X +
    C (C (c 5)) * X ^ 2

/-- **Frey.01 (independence of the bicanonical basis).** No nonzero combination of
`1, x, x², z, xz, z²` vanishes on the quartic `z⁴ = f(x)`: a polynomial of `z`-degree at most two
divisible by the monic quartic `z⁴ - f(x)` is zero ("a plane quartic lies on no conic"). -/
theorem frey_bicanonical_independent {K : Type*} [Field K] (a b : K) (c : Fin 6 → K)
    (h : (X ^ 4 - C (freyF a b)) ∣ bicanonicalCombination c) : c = 0 := by
  have hmonic : (X ^ 4 - C (freyF a b) : K[X][X]).natDegree = 4 := by
    rw [natDegree_sub_C, natDegree_X_pow]
  have hdeg : (bicanonicalCombination c).natDegree < 4 := by
    have : (bicanonicalCombination c).natDegree ≤ 2 := by
      unfold bicanonicalCombination
      compute_degree
    omega
  have h0 := eq_zero_of_dvd_of_natDegree_lt h (by rw [hmonic]; exact hdeg)
  have e0 : (bicanonicalCombination c).coeff 0 = C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 := by
    simp only [bicanonicalCombination, coeff_add, coeff_C_zero, coeff_C_mul_X, coeff_C_mul_X_pow]
    simp
  have e1 : (bicanonicalCombination c).coeff 1 = C (c 3) + C (c 4) * X := by
    simp only [bicanonicalCombination, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    simp
  have e2 : (bicanonicalCombination c).coeff 2 = C (c 5) := by
    simp only [bicanonicalCombination, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    simp
  rw [h0, coeff_zero] at e0 e1 e2
  have h00 := congrArg (fun p => p.coeff 0) e0
  have h01 := congrArg (fun p => p.coeff 1) e0
  have h02 := congrArg (fun p => p.coeff 2) e0
  have h10 := congrArg (fun p => p.coeff 0) e1
  have h11 := congrArg (fun p => p.coeff 1) e1
  have h20 := congrArg (fun p => p.coeff 0) e2
  simp [coeff_X, coeff_C, coeff_X_pow] at h00 h01 h02 h10 h11 h20
  funext i
  fin_cases i <;> simp_all

/-- **Frey.01 (Riemann–Roch count).** On a curve of genus `g = 3`, the bicanonical system has
degree `2(2g - 2) = 8 > 2g - 2`, so `h⁰(2K) = 8 - g + 1 = 6`, matching the six independent
monomials. -/
theorem frey_bicanonical_dim {g h0 : ℤ} (hg : g = 3) (hRR : h0 = 2 * (2 * g - 2) - g + 1) :
    h0 = 6 := by
  subst hg; omega

/-! ## Frey.02 -/

/-- **Frey.02 (divisor kernel construction, local form).** Let `τ` be a nonzerodivisor (a local
equation of `D`) and `t̃` a lift of `t ∈ O_D`. The kernel
`F_t = {(u, v) : u - t̃ v ∈ (τ)}` of `O² → O_D`, `(u, v) ↦ u - t v`, is free on `(τ, 0)` and
`(t̃, 1)`: these lie in the kernel, and every element of the kernel is uniquely
`α (τ, 0) + β (t̃, 1)`. The second projection has kernel `(τ) × 0 ≅ O(-D)`. -/
theorem divisor_kernel_basis {A : Type*} [CommRing A] {τ : A} (hτ : IsSMulRegular A τ)
    (t : A) :
    (∃ c : A, τ - t * 0 = τ * c) ∧ (∃ c : A, t - t * 1 = τ * c) ∧
    ∀ u v : A, (∃ c, u - t * v = τ * c) →
      ∃! p : A × A, (u, v) = (p.1 * τ + p.2 * t, p.2) := by
  refine ⟨⟨1, by ring⟩, ⟨0, by ring⟩, fun u v ⟨c, hc⟩ => ⟨(c, v), ?_, ?_⟩⟩
  · simp only [Prod.mk.injEq, and_true]
    linear_combination hc
  · rintro ⟨α, β⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : τ * α = τ * c := by linear_combination -h1 + hc
    have := hτ (by simpa [smul_eq_mul, mul_comm] using this)
    simp [this]

/-- **Frey.02 (the connecting cocycle).** If `t̃, t̃'` are two lifts of `t`, with
`t̃ - t̃' = τ g`, then `(t̃, 1) = (t̃', 1) + g (τ, 0)`: the transition between the local bases is
unipotent with entry `g = (t̃ - t̃')/τ`, the Čech cocycle of the connecting image of `t`. -/
theorem divisor_kernel_transition {A : Type*} [CommRing A] (τ t t' g : A)
    (hg : t - t' = τ * g) : ((t, 1) : A × A) = (t', 1) + g • (τ, 0) := by
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq,
    and_true]
  linear_combination hg

/-! ## Frey.03 -/

/-- The multiplicity of the value `α` in a branch tuple `t`. -/
def branchMult {K : Type*} [DecidableEq K] (t : Fin 4 → K) (α : K) : ℕ :=
  (Finset.univ.filter fun i => t i = α).card

/-- The largest multiplicity `m(t)` of a branch value. -/
def maxBranchMult {K : Type*} [DecidableEq K] (t : Fin 4 → K) : ℕ :=
  Finset.univ.sup fun i => branchMult t (t i)

lemma branchMult_le_max {K : Type*} [DecidableEq K] (t : Fin 4 → K) (α : K) :
    branchMult t α ≤ maxBranchMult t := by
  by_cases h : ∃ i, t i = α
  · obtain ⟨i, rfl⟩ := h
    exact Finset.le_sup (f := fun i => branchMult t (t i)) (Finset.mem_univ i)
  · push_neg at h
    have : branchMult t α = 0 := by
      simp [branchMult, h]
    omega

lemma exists_branchMult_eq_max {K : Type*} [DecidableEq K] (t : Fin 4 → K) :
    ∃ i, branchMult t (t i) = maxBranchMult t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => branchMult t (t i))
  exact ⟨i, hi.symm⟩

/-- **Frey.03 (forced zeros).** For a candidate subline with constant direction `(α, 1)`, the
section `h` must vanish at every branch point with `t_i ≠ α`; there are at least `4 - m(t)` such
points. Hence every saturated line subbundle has degree `≤ 4 - (4 - m(t)) = m(t)`. -/
theorem frey_forced_zeros {K : Type*} [DecidableEq K] (t : Fin 4 → K) (α : K) :
    4 - maxBranchMult t ≤ (Finset.univ.filter fun i => t i ≠ α).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin 4 => t i = α)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have := branchMult_le_max t α
  unfold branchMult at this
  simp only [ne_eq]
  omega

/-- **Frey.03 (degree of the destabilizing subline).** Choosing a value `α` of maximal
multiplicity, the complement `D'` has exactly `4 - m(t)` points, so `ω(-D')` has degree
`4 - (4 - m(t)) = m(t)`. -/
theorem frey_max_subline_degree {K : Type*} [DecidableEq K] (t : Fin 4 → K) :
    ∃ α : K, 4 - (Finset.univ.filter fun i => t i ≠ α).card = maxBranchMult t := by
  obtain ⟨i, hi⟩ := exists_branchMult_eq_max t
  refine ⟨t i, ?_⟩
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin 4 => t j = t i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold branchMult at hi
  simp only [ne_eq]
  omega

/-- **Frey.03 (exact stability classification, numerical part).** Suppose the maximal degree of
a saturated line subbundle of `E_t` (rank two, degree four, slope two) equals `m(t)` (the
geometric content of Frey.03, cf. `frey_forced_zeros` and `frey_max_subline_degree`). Then `E_t`
is stable (all sublines of degree `< 2`) iff the four branch values are pairwise distinct;
semistable (all sublines of degree `≤ 2`) iff no value occurs three times; and unstable iff some
value occurs at least three times. -/
theorem frey_stability {K : Type*} [DecidableEq K] (t : Fin 4 → K) (maxDeg : ℕ)
    (hmax : maxDeg = maxBranchMult t) :
    (maxDeg < 2 ↔ Function.Injective t) ∧
    (maxDeg ≤ 2 ↔ ∀ α, branchMult t α ≤ 2) ∧
    (2 < maxDeg ↔ ∃ α, 3 ≤ branchMult t α) := by
  subst hmax
  have hmem : ∀ α, branchMult t α ≤ maxBranchMult t := branchMult_le_max t
  obtain ⟨i₀, hi₀⟩ := exists_branchMult_eq_max t
  refine ⟨⟨fun h i j hij => ?_, fun h => ?_⟩, ⟨fun h α => (hmem α).trans h, fun h => ?_⟩,
    ⟨fun h => ⟨t i₀, by omega⟩, fun ⟨α, hα⟩ => by have := hmem α; omega⟩⟩
  · by_contra hne
    have : 2 ≤ branchMult t (t i) := by
      unfold branchMult
      have : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ.filter fun k => t k = t i := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hij]
      calc 2 = ({i, j} : Finset (Fin 4)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card this
    have := hmem (t i)
    omega
  · rw [← hi₀]
    unfold branchMult
    have : Finset.univ.filter (fun k => t k = t i₀) ⊆ {i₀} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [h hk]
    have := Finset.card_le_card this
    simp only [Finset.card_singleton] at this
    omega
  · rw [← hi₀]; exact h _

end ArithCoh
