import RequestProject.Deligne.GenDivisor
import RequestProject.Deligne.P1Bundle

/-!
# The moving lemma, part 1: curves finite and locally free over `ℙ¹_R` (D3c-1)

**Framework** (`P1Cover`). A two-chart curve `X → ℙ¹_R`, finite and locally free of degree `d`:
* chart rings `A₀ ⊇ R[x]`, `A₁ ⊇ R[y]` and the overlap `A₀₁`, with `ρ₀ x · ρ₁ y = 1`;
* coordinates `A₀ ≅ R[x]^d`, `A₁ ≅ R[y]^d`, `A₀₁ ≅ R[x^±]^d`, linear over `x`, `y`, `x`;
* the restrictions are D4d-1's `iA` and `rB g`, where `g` is the transition matrix of `π_* 𝒪`.

`E = π^*∞ = V(y)` is relatively ample. The line bundles trivial on both charts are the `L_u`, for
a transition unit `u ∈ A₀₁ˣ`: sections `(a, c)` with `ρ₀ a = u ρ₁ c`, and `L_u(nE) = L_{u xⁿ}`.

**Results.** All hold over any commutative ring `R`, uniformly: no fibres and no residue fields.
* `lamMat`, `mulMat`, `bm`: an `R[x^±]`-linear map of `Λ` is a matrix, and `π_* L_u` has matrix
  `bm u = [u]·g`.
* `h1_zero`, `h1_twist_vanish`: **Serre vanishing**. `H¹(L_u(kE)) = 0` for `k ≥ N`, where `N`
  bounds the degrees of `(π_* L_u)⁻¹`.
* **`exists_section`**: for `n > N`, `L_u(nE)` has a global section `s = (s₀, 1 + y c)`. So
  `s|_E = 1` holds on the nose (`section_restrict_E`), not merely fibrewise. It is the Čech lift of
  `1` through `H¹(L_u((n−1)E)) = 0`.
* `exists_xpow_mul`, `eq_zero_of_forall_ypow_dvd`, `one_add_y_mul_regular(01)`, `surj_mod`:
  `A₀₁ = A₁[1/y]`; `A₁` is `y`-adically separated; `1 + y c` is regular on `A₁` and on `A₀₁`;
  `y` is a unit modulo `1 + y c`.
* `bun`, `L`: `L_u` as a D3b-1 bundle (`CBun`), with the window model of D4d-1. This needs a
  connected base, for the rank of the model.
* **`secDiv`**: the divisor of a section `s` of `L_w` is a D3b-2 general divisor step
  `L_u → L_{uw}`, with `K = (A₀/s₀ × A₁/s₁ → A₀₁/s)`.
* `eDiv`, `sDiv`: its two instances in the moving lemma, along `nE` (`s = (1, yⁿ)`) and along
  `D = div(s)` for the moving section.
* `P1Cover.self`: regression instance, `ℙ¹_R` as a degree-one cover of itself.

Still open (D3c-2): `Γ(D, ·)` is finite projective of rank `deg D`, by flatness (`1 + y c` stays
regular after any base change); the restriction isomorphisms; and hence `⟨,⟩` biadditive for all
`L_u`.
-/

noncomputable section

open Polynomial LaurentPolynomial Module Matrix TensorProduct

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

variable (R : Type u) [CommRing R]

/-- **A two-chart curve finite and locally free of degree `d` over `ℙ¹_R`**: the chart rings
`A₀ ⊃ R[x]`, `A₁ ⊃ R[y]` and the overlap `A₀₁`, with coordinates in which `A₀ = R[x]^d`,
`A₁ = R[y]^d` (`R[x]`- resp. `R[y]`-linearly) and `A₀₁ = R[x^±]^d` (`R[x^±]`-linearly). The
restrictions are `iA` and `rB g`, where `g` is the transition matrix of `π_* 𝒪`. -/
structure P1Cover where
  A0 : Type u
  A1 : Type u
  A01 : Type u
  [cA0 : CommRing A0] [aA0 : Algebra R A0]
  [cA1 : CommRing A1] [aA1 : Algebra R A1]
  [cA01 : CommRing A01] [aA01 : Algebra R A01]
  ρ0 : A0 →ₐ[R] A01
  ρ1 : A1 →ₐ[R] A01
  x0 : A0
  y1 : A1
  hxy : ρ0 x0 * ρ1 y1 = 1
  d : ℕ
  e0 : A0 ≃ₗ[R] (Fin d → R[X])
  e1 : A1 ≃ₗ[R] (Fin d → R[X])
  e01 : A01 ≃ₗ[R] Lam R d
  he0 : ∀ a, e0 (x0 * a) = (X : R[X]) • e0 a
  he1 : ∀ a, e1 (y1 * a) = (X : R[X]) • e1 a
  he01 : ∀ c, e01 (ρ0 x0 * c) = (LaurentPolynomial.T 1 : R[T;T⁻¹]) • e01 c
  g : Matrix (Fin d) (Fin d) R[T;T⁻¹]
  g' : Matrix (Fin d) (Fin d) R[T;T⁻¹]
  hgg : g * g' = 1
  hg'g : g' * g = 1
  hr0 : ∀ a, e01 (ρ0 a) = iA R d (e0 a)
  hr1 : ∀ a, e01 (ρ1 a) = rB g (e1 a)

attribute [instance] P1Cover.cA0 P1Cover.aA0 P1Cover.cA1 P1Cover.aA1 P1Cover.cA01 P1Cover.aA01

/-! ### `R[x^±]`-linear maps of `Λ` are matrices -/

section LamMat

variable {R} {r : ℕ}

lemma T_smul_T_smul (m n : ℤ) (v : Lam R r) :
    (LaurentPolynomial.T m : R[T;T⁻¹]) • (LaurentPolynomial.T n : R[T;T⁻¹]) • v =
      (LaurentPolynomial.T (m + n) : R[T;T⁻¹]) • v := by
  rw [smul_smul, ← LaurentPolynomial.T_add]

/-- An `R`-linear endomorphism of `Λ` commuting with `x` commutes with every `x^n`, `n ∈ ℤ`. -/
lemma map_T_smul (f : Lam R r →ₗ[R] Lam R r)
    (hf : ∀ v, f ((LaurentPolynomial.T 1 : R[T;T⁻¹]) • v) = (LaurentPolynomial.T 1 : R[T;T⁻¹]) • f v)
    (n : ℤ) (v : Lam R r) :
    f ((LaurentPolynomial.T n : R[T;T⁻¹]) • v) = (LaurentPolynomial.T n : R[T;T⁻¹]) • f v := by
  induction n using Int.induction_on generalizing v with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih => rw [← T_smul_T_smul, ih, hf, T_smul_T_smul]
  | pred k ih =>
    have h := hf ((LaurentPolynomial.T (-(k : ℤ) - 1) : R[T;T⁻¹]) • v)
    rw [T_smul_T_smul, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih] at h
    have h2 := congrArg (fun w => (LaurentPolynomial.T (-1) : R[T;T⁻¹]) • w) h
    simp only [T_smul_T_smul] at h2
    rw [show (-1 : ℤ) + 1 = 0 by ring, LaurentPolynomial.T_zero, one_smul] at h2
    rw [← h2, show (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 by ring]

lemma smul_eq_C_smul (a : R) (w : Lam R r) :
    a • w = (LaurentPolynomial.C a : R[T;T⁻¹]) • w := by
  funext i; simp [LaurentPolynomial.smul_eq_C_mul]

/-- ... and hence is `R[x^±]`-linear. -/
lemma map_laurent_smul (f : Lam R r →ₗ[R] Lam R r)
    (hf : ∀ v, f ((LaurentPolynomial.T 1 : R[T;T⁻¹]) • v) = (LaurentPolynomial.T 1 : R[T;T⁻¹]) • f v)
    (p : R[T;T⁻¹]) (v : Lam R r) : f (p • v) = p • f v := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | C_mul_T n a =>
    rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul, ← smul_eq_C_smul, ← smul_eq_C_smul,
      map_smul, map_T_smul f hf]

/-- The matrix of an `R[x^±]`-linear endomorphism of `Λ`. -/
def lamMat (f : Lam R r →ₗ[R] Lam R r) : Matrix (Fin r) (Fin r) R[T;T⁻¹] :=
  fun i j => f (Pi.single j 1) i

lemma lamMat_mulVec (f : Lam R r →ₗ[R] Lam R r)
    (hf : ∀ v, f ((LaurentPolynomial.T 1 : R[T;T⁻¹]) • v) = (LaurentPolynomial.T 1 : R[T;T⁻¹]) • f v)
    (v : Lam R r) : lamMat f *ᵥ v = f v := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Lam R r) := by
    ext i n; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, map_laurent_smul f hf, Pi.smul_apply, smul_eq_mul, mulVec,
    dotProduct, lamMat]
  exact Finset.sum_congr rfl fun j _ => mul_comm (f (Pi.single j 1) i) (v j)

lemma mulVec_injective {M M' : Matrix (Fin r) (Fin r) R[T;T⁻¹]}
    (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_apply] using this

end LamMat

namespace P1Cover

variable {R} (C : P1Cover R)

lemma hyx : C.ρ1 C.y1 * C.ρ0 C.x0 = 1 := by rw [mul_comm]; exact C.hxy

lemma ρ0_injective : Function.Injective C.ρ0 := fun a b h =>
  C.e0.injective (iA_injective (R := R) (r := C.d) (by rw [← C.hr0, ← C.hr0, h]))

lemma he01_T (n : ℕ) (c : C.A01) :
    C.e01 (C.ρ0 C.x0 ^ n * c) = (LaurentPolynomial.T n : R[T;T⁻¹]) • C.e01 c := by
  induction n generalizing c with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [pow_succ', mul_assoc, C.he01, ih, T_smul_T_smul]; push_cast; rw [add_comm]

lemma he01_y (c : C.A01) :
    C.e01 (C.ρ1 C.y1 * c) = (LaurentPolynomial.T (-1) : R[T;T⁻¹]) • C.e01 c := by
  have h := C.he01 (C.ρ1 C.y1 * c)
  rw [← mul_assoc, C.hxy, one_mul] at h
  rw [h, T_smul_T_smul]; simp [LaurentPolynomial.T_zero]

/-- The matrix of multiplication by `u` on the overlap. -/
def mulMat (u : C.A01) : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹] :=
  lamMat (C.e01.toLinearMap ∘ₗ LinearMap.mulLeft R u ∘ₗ C.e01.symm.toLinearMap)

lemma mulMat_mulVec (u : C.A01) (v : Lam R C.d) :
    C.mulMat u *ᵥ v = C.e01 (u * C.e01.symm v) := by
  refine lamMat_mulVec _ (fun w => ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
  have : C.e01.symm ((LaurentPolynomial.T 1 : R[T;T⁻¹]) • w) = C.ρ0 C.x0 * C.e01.symm w := by
    apply C.e01.injective; rw [C.he01, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [this, ← C.he01, mul_left_comm]

lemma mulMat_mul (u u' : C.A01) : C.mulMat (u * u') = C.mulMat u * C.mulMat u' :=
  mulVec_injective fun v => by
    rw [← mulVec_mulVec, mulMat_mulVec, mulMat_mulVec, mulMat_mulVec,
      LinearEquiv.symm_apply_apply, mul_assoc]

lemma mulMat_one : C.mulMat 1 = 1 :=
  mulVec_injective fun v => by rw [mulMat_mulVec, one_mul, LinearEquiv.apply_symm_apply,
    one_mulVec]

/-! ### Line bundles: transition units and their matrices -/

/-- **The transition matrix of `π_* L_u`**, for the line bundle `L_u` with transition unit `u`
(sections `(a, c)` with `ρ₀ a = u ρ₁ c`). -/
def bm (u : C.A01ˣ) : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹] := C.mulMat u * C.g

/-- Its inverse. -/
def bm' (u : C.A01ˣ) : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹] := C.g' * C.mulMat ↑u⁻¹

lemma bm_mul_bm' (u : C.A01ˣ) : C.bm u * C.bm' u = 1 := by
  rw [bm, bm', Matrix.mul_assoc, ← Matrix.mul_assoc C.g, C.hgg, Matrix.one_mul, ← mulMat_mul,
    Units.mul_inv, mulMat_one]

lemma bm'_mul_bm (u : C.A01ˣ) : C.bm' u * C.bm u = 1 := by
  rw [bm, bm', Matrix.mul_assoc, ← Matrix.mul_assoc (C.mulMat _), ← mulMat_mul,
    Units.inv_mul, mulMat_one, Matrix.one_mul, C.hg'g]

lemma bm_spec (u : C.A01ˣ) (c : C.A1) : C.e01 (↑u * C.ρ1 c) = rB (C.bm u) (C.e1 c) := by
  rw [rB_apply, bm, ← mulVec_mulVec, ← rB_apply, ← C.hr1, mulMat_mulVec,
    LinearEquiv.symm_apply_apply]

/-- **Twisting by `nE`** (`E = V(y)`, the fibre at `∞`) multiplies the transition by `x^n`. -/
lemma twist_spec {u : C.A01} {h : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹]}
    (hu : ∀ c, C.e01 (u * C.ρ1 c) = rB h (C.e1 c)) (n : ℕ) (c : C.A1) :
    C.e01 ((u * C.ρ0 C.x0 ^ n) * C.ρ1 c) = rB ((LaurentPolynomial.T n : R[T;T⁻¹]) • h) (C.e1 c) := by
  rw [mul_comm u, mul_assoc, he01_T, hu, rB_apply, rB_apply, smul_mulVec]

end P1Cover



/-! ### Serre vanishing on `ℙ¹_R`, sharp form -/

section H1

variable {R} {r : ℕ} {h h' : Matrix (Fin r) (Fin r) R[T;T⁻¹]} (hhh : h * h' = 1)

include hhh in
/-- **The tail lies in the chart at `∞`**, from an upper bound on `h⁻¹` alone:
`x^m eᵢ ∈ h · R[x⁻¹]^r` for `m ≤ −U` if `h⁻¹` has no terms of degree `> U`. -/
lemma single_mem_rB_ub {U : ℤ} (hU : ∀ i j n, U < n → h' i j n = 0) (i : Fin r) (m : ℤ)
    (hm : m ≤ -U) : ∃ c, rB h c = Pi.single i (LaurentPolynomial.T m) := by
  set q := h' *ᵥ Pi.single i (LaurentPolynomial.T m : R[T;T⁻¹])
  let c : Fin r → R[X] := fun j => trunc (invert (q j))
  have hc : ∀ j, toLaurent (c j) = invert (q j) := fun j => by
    apply eq_toL_of_nonneg
    intro n hn
    rw [invert_apply]
    show (h' *ᵥ Pi.single i (LaurentPolynomial.T m : R[T;T⁻¹])) j (-n) = 0
    rw [mulVec_single_apply, mul_comm, T_mul_apply]
    exact hU j i _ (by omega)
  refine ⟨c, ?_⟩
  have hI : iI R r c = q := funext fun j => by rw [iI_apply, hc, involutive_invert]
  rw [rB_apply, hI, mulVec_mulVec, hhh, one_mulVec]

include hhh in
/-- **`H¹ = 0` on `ℙ¹_R`** for the bundle with transition matrix `h`, as soon as `h⁻¹` has no
terms of degree `> 1`. Uniform over any commutative ring `R`. -/
theorem h1_zero (hU : ∀ i j n, 1 < n → h' i j n = 0) :
    ∀ z : Lam R r, ∃ x, z = cech2 (iA R r) (rB h) x := by
  intro z
  have hS : (⊤ : Submodule R (Lam R r)) ≤ LinearMap.range (cech2 (iA R r) (rB h)) := by
    rw [← lamBasis.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, m⟩, rfl⟩
    rw [lamBasis_apply]
    by_cases hm0 : 0 ≤ m
    · exact ⟨(-Pi.single i (X ^ m.toNat), 0), by
        rw [cech2_apply, map_zero, map_neg, zero_sub, neg_neg, iA_single,
          Int.toNat_of_nonneg hm0]⟩
    · obtain ⟨c, hc⟩ := single_mem_rB_ub hhh hU i m (by omega)
      exact ⟨(0, c), by rw [cech2_apply, map_zero, sub_zero, hc]⟩
  obtain ⟨x, hx⟩ := hS (Submodule.mem_top (x := z))
  exact ⟨x, hx.symm⟩

include hhh in
/-- Twisting by `x^k` keeps the inverse. -/
lemma twist_mul (k : ℤ) :
    ((LaurentPolynomial.T k : R[T;T⁻¹]) • h) * ((LaurentPolynomial.T (-k) : R[T;T⁻¹]) • h') = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_smul, hhh]

end H1

namespace P1Cover

variable {R} (C : P1Cover R)

/-- **`H¹(L_u) = 0`** on the cover, from the matrix of `π_* L_u`. -/
theorem h1_vanish {u : C.A01} {h h' : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹]} (hhh : h * h' = 1)
    (hu : ∀ c, C.e01 (u * C.ρ1 c) = rB h (C.e1 c)) (hU : ∀ i j n, 1 < n → h' i j n = 0) :
    ∀ z : C.A01, ∃ a c, z = u * C.ρ1 c - C.ρ0 a := by
  intro z
  obtain ⟨⟨a, c⟩, hz⟩ := h1_zero hhh hU (C.e01 z)
  refine ⟨C.e0.symm a, C.e1.symm c, C.e01.injective ?_⟩
  rw [hz, cech2_apply, map_sub, hu, C.hr0]
  simp

/-- **Serre vanishing on the cover**: `H¹(L_u(kE)) = 0` for `k ≥ N`, where `N` bounds the
degrees of `(π_* L_u)⁻¹`. Uniform over any commutative ring `R`. -/
theorem h1_twist_vanish (u : C.A01ˣ) {N : ℕ}
    (hN : ∀ i j n, (N : ℤ) < |n| → C.bm' u i j n = 0) (k : ℕ) (hk : N ≤ k) :
    ∀ z : C.A01, ∃ a c, z = (↑u * C.ρ0 C.x0 ^ k) * C.ρ1 c - C.ρ0 a :=
  C.h1_vanish (twist_mul (C.bm_mul_bm' u) k) (C.twist_spec (C.bm_spec u) k)
    (h' := (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • C.bm' u) (fun i j n hn => by
    rw [Matrix.smul_apply, smul_eq_mul, T_mul_apply]
    exact hN i j _ (by rw [abs_of_pos (by omega)]; omega))

/-- **The moving section, uniformly over `R`**: for every line bundle `L_u` and every
`n > N`, `L_u(nE)` has a global section `s = (s₀, s₁)` with `s₁ = 1 + y c` **on the nose**, i.e.
`s|_E = 1` in `A₁/(y)`: no residue fields or fibres are involved. It is the Čech lift of `1` through
`H¹(L_u((n−1)E)) = 0`. -/
theorem exists_section (u : C.A01ˣ) : ∃ N : ℕ, ∀ n, N < n → ∃ (s0 : C.A0) (c : C.A1),
    C.ρ0 s0 = (↑u * C.ρ0 C.x0 ^ n) * C.ρ1 (1 + C.y1 * c) := by
  obtain ⟨N, hN⟩ := exists_matrix_bound (C.bm' u)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, c, hac⟩ := C.h1_twist_vanish u hN (n - 1) (by omega) (-(↑u * C.ρ0 C.x0 ^ n))
  refine ⟨a, c, ?_⟩
  have hx : C.ρ0 C.x0 ^ n = C.ρ0 C.x0 ^ (n - 1) * C.ρ0 C.x0 := by
    rw [← pow_succ]; congr 1; omega
  rw [hx] at hac ⊢
  rw [map_add, map_one, map_mul]
  linear_combination hac - (↑u * C.ρ0 C.x0 ^ (n - 1) * C.ρ1 c) * C.hxy

/-- `s|_E = 1`: the restriction of the moving section to `E = V(y)` is the unit `1`. -/
lemma section_restrict_E (c : C.A1) :
    Ideal.Quotient.mk (Ideal.span {C.y1}) (1 + C.y1 * c) = 1 := by
  rw [map_add, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _)), zero_mul, add_zero]

/-! ### Line bundles on the cover as `CBun`s -/

section Bun

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **The line bundle `L_u`** (transition `u`: `r₀ = ρ₀`, `r₁ = u · ρ₁`) as a D3b-1 bundle,
given a matrix `h` of `π_* L_u` with inverse `h'`. The model is the window model of D4d-1,
transported along the coordinates (connected base, for the rank of the model). -/
abbrev bun (u : C.A01) (h h' : Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹]) (hhh : h * h' = 1)
    (hh'h : h' * h = 1) (hu : ∀ c, C.e01 (u * C.ρ1 c) = rB h (C.e1 c)) : CBun R C.A0 C.A1 :=
  haveI := p1Bundle_model_finite hhh hh'h (bundleN_g h h') (bundleN_g' h h')
  haveI := p1Bundle_model_projective hhh hh'h (bundleN_g h h') (bundleN_g' h h')
  { M0 := C.A0
    M1 := C.A1
    M01 := C.A01
    fr0 := LinearEquiv.refl _ _
    fr1 := LinearEquiv.refl _ _
    r0 := C.ρ0.toLinearMap
    r1 := LinearMap.mulLeft R u ∘ₗ C.ρ1.toLinearMap
    P0 := fpP0 (cech2 (iA R C.d) (rB h)) (fW (R := R) (bundleN h h'))
    n := C.d * bundleN h h'
    dP := fpD _ _
    u0 := (C.e0.prodCongr C.e1).symm.toLinearMap ∘ₗ fpU0 _ _
    u1 := C.e01.symm.toLinearMap ∘ₗ fW _
    model := (fp_isQIso _ _ (win_hf _ hhh (bundleN_g' h h'))).comp
      (isQIso_of_iso (C.e0.prodCongr C.e1).symm C.e01.symm (LinearMap.ext fun x =>
        C.e01.injective (by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
            cech2_apply, map_sub, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, hu, C.hr0,
            LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply])))
    p0 := (hasRank_of_preconnected
      (fpP0 (cech2 (iA R C.d) (rB h)) (fW (R := R) (bundleN h h')))).choose
    hP0 := (hasRank_of_preconnected _).choose_spec }

end Bun

end P1Cover


/-! ### The algebra of the cover: `A₀₁ = A₁[1/y]`, `y`-adic separatedness -/

namespace P1Cover

variable {R} (C : P1Cover R)

lemma iI_injective {r : ℕ} : Function.Injective (iI R r) := fun a b h => funext fun i => by
  have := congrFun h i
  rw [iI_apply, iI_apply] at this
  exact Polynomial.toLaurent_injective (involutive_invert.injective this)

lemma ρ1_injective : Function.Injective C.ρ1 := fun a b h => by
  have h1 := congrArg C.e01 h
  rw [C.hr1, C.hr1, rB_apply, rB_apply] at h1
  have h2 := congrArg (fun v => C.g' *ᵥ v) h1
  simp only [mulVec_mulVec, C.hg'g, one_mulVec] at h2
  exact C.e1.injective (iI_injective h2)

/-- **`A₀₁ = A₁[1/y]`**: every element of the overlap is `x^k ρ₁(b)`. -/
lemma exists_xpow_mul (z : C.A01) : ∃ (k : ℕ) (b : C.A1), z = C.ρ0 C.x0 ^ k * C.ρ1 b := by
  obtain ⟨M, hM⟩ := exists_ub (C.g' *ᵥ C.e01 z)
  set k := M.toNat
  set w : Lam R C.d := (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) • (C.g' *ᵥ C.e01 z)
  have hw : ∀ j n, 0 < n → w j n = 0 := fun j n hn => by
    simp only [w, Pi.smul_apply, smul_eq_mul, T_mul_apply]
    exact hM j _ (by omega)
  let b' : Fin C.d → R[X] := fun j => trunc (invert (w j))
  have hb' : iI R C.d b' = w := funext fun j => by
    rw [iI_apply]
    rw [eq_toL_of_nonneg _ (fun n hn => by rw [invert_apply]; exact hw j _ (by omega)),
      involutive_invert]
  refine ⟨k, C.e1.symm b', C.e01.injective ?_⟩
  rw [C.he01_T, C.hr1, LinearEquiv.apply_symm_apply, rB_apply, hb']
  simp only [w, Matrix.mulVec_smul, mulVec_mulVec, C.hgg, one_mulVec, T_smul_T_smul]
  rw [show (k : ℤ) + -(k : ℤ) = 0 by ring, LaurentPolynomial.T_zero, one_smul]

lemma he1_pow (m : ℕ) (b : C.A1) : C.e1 (C.y1 ^ m * b) = (X ^ m : R[X]) • C.e1 b := by
  induction m generalizing b with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, C.he1, ih, smul_smul, ← pow_succ']

/-- **`A₁` is `y`-adically separated.** -/
lemma eq_zero_of_forall_ypow_dvd (b : C.A1) (h : ∀ m, ∃ b', b = C.y1 ^ m * b') : b = 0 := by
  apply C.e1.injective
  rw [map_zero]
  funext j
  ext i
  obtain ⟨b', hb'⟩ := h (i + 1)
  rw [hb', he1_pow, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', if_neg (by omega)]
  rfl

/-- **`1 + y c` is a non-zero-divisor on `A₁`**, uniformly over `R` (no fibres): if
`(1 + y c) b = 0` then `b = (−c)^m y^m b` for all `m`. -/
lemma one_add_y_mul_regular (c b : C.A1) (h : (1 + C.y1 * c) * b = 0) : b = 0 := by
  have hb : b = -(C.y1 * c * b) := by linear_combination h
  refine C.eq_zero_of_forall_ypow_dvd b fun m => ⟨(-c) ^ m * b, ?_⟩
  induction m with
  | zero => simp
  | succ k ih =>
    calc b = C.y1 ^ k * ((-c) ^ k * b) := ih
      _ = C.y1 ^ k * ((-c) ^ k * -(C.y1 * c * b)) := by rw [← hb]
      _ = C.y1 ^ (k + 1) * ((-c) ^ (k + 1) * b) := by ring

/-- `x` as a unit of the overlap. -/
def xU : C.A01ˣ := ⟨C.ρ0 C.x0, C.ρ1 C.y1, C.hxy, C.hyx⟩

/-- **`ρ₁(1 + y c)` is a non-zero-divisor on `A₀₁`.** -/
lemma one_add_y_mul_regular01 (c : C.A1) (z : C.A01) (h : C.ρ1 (1 + C.y1 * c) * z = 0) :
    z = 0 := by
  obtain ⟨k, b, rfl⟩ := C.exists_xpow_mul z
  have h1 : C.ρ1 ((1 + C.y1 * c) * b) = 0 := by
    have := congrArg (fun t => C.ρ1 C.y1 ^ k * t) h
    simp only [mul_zero] at this
    rw [← this, map_mul]
    have hk : C.ρ1 C.y1 ^ k * C.ρ0 C.x0 ^ k = 1 := by rw [← mul_pow, C.hyx, one_pow]
    linear_combination (-(C.ρ1 (1 + C.y1 * c) * C.ρ1 b)) * hk
  rw [← map_zero C.ρ1] at h1
  rw [C.one_add_y_mul_regular c b (C.ρ1_injective h1), map_zero, mul_zero]

/-- **`A₁/(1 + y c) → A₀₁/(1 + y c)` is onto**: `y` is a unit modulo `1 + y c`. -/
lemma surj_mod (c : C.A1) (z : C.A01) :
    ∃ c' q, z = C.ρ1 c' + C.ρ1 (1 + C.y1 * c) * q := by
  obtain ⟨k, b, rfl⟩ := C.exists_xpow_mul z
  obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow (1 : C.A1) (-(C.y1 * c)) k
  have h1 : (1 : C.A1) - -(C.y1 * c) = 1 + C.y1 * c := by ring
  rw [h1, one_pow] at he
  -- `1 - (-yc)^k = (1 + yc) e`
  refine ⟨(-c) ^ k * b, C.ρ0 C.x0 ^ k * C.ρ1 (e * b), ?_⟩
  have hk : C.ρ0 C.x0 ^ k * C.ρ1 C.y1 ^ k = 1 := by rw [← mul_pow, C.hxy, one_pow]
  have h2 := congrArg C.ρ1 he
  simp only [map_sub, map_one, map_pow, map_mul, map_neg, map_add] at h2 ⊢
  linear_combination (C.ρ0 C.x0 ^ k * C.ρ1 b) * h2 + ((-C.ρ1 c) ^ k * C.ρ1 b) * hk

end P1Cover


/-! ### The divisor of a section as a general divisor step -/

namespace P1Cover

variable {R} (C : P1Cover R) [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **The line bundle `L_u`** with transition unit `u`, as a D3b-1 bundle. -/
abbrev L (u : C.A01ˣ) : CBun R C.A0 C.A1 :=
  C.bun ↑u (C.bm u) (C.bm' u) (C.bm_mul_bm' u) (C.bm'_mul_bm u) (C.bm_spec u)

lemma L_cech (u : C.A01ˣ) (x : C.A0 × C.A1) :
    cech2 (C.L u).r0 (C.L u).r1 x = (u : C.A01) * C.ρ1 x.2 - C.ρ0 x.1 := rfl

variable (u v w : C.A01ˣ) (hv : (v : C.A01) = u * w) {s0 : C.A0} {s1 : C.A1}
  (hs : C.ρ0 s0 = ↑w * C.ρ1 s1)
  (hσ : ∀ z, C.ρ0 s0 * z = 0 → z = 0) (hsurj : ∀ z, ∃ c q, z = C.ρ1 c + C.ρ0 s0 * q)

include hσ in
lemma s0_regular (a : C.A0) (h : s0 * a = 0) : a = 0 := by
  apply C.ρ0_injective
  rw [map_zero]
  exact hσ _ (by rw [← map_mul, h, map_zero])

include hs hσ in
lemma s1_regular (c : C.A1) (h : s1 * c = 0) : c = 0 := by
  apply C.ρ1_injective
  rw [map_zero]
  exact hσ _ (by rw [hs, mul_assoc, ← map_mul, h, map_zero, mul_zero])

lemma le0 : Ideal.span {s0} ≤ (Ideal.span {C.ρ0 s0}).comap C.ρ0 :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))

include hs in
lemma le1 : Ideal.span {s1} ≤ (Ideal.span {C.ρ0 s0}).comap C.ρ1 :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr
    (Ideal.mem_span_singleton'.mpr ⟨↑w⁻¹, by rw [hs, ← mul_assoc, Units.inv_mul, one_mul]⟩))

/-- The differential of `K = (𝒪_D ⊗ L(D) on the charts → on the overlap)`. -/
def dKs : ((C.A0 ⧸ Ideal.span {s0}) × (C.A1 ⧸ Ideal.span {s1})) →ₗ[R]
    (C.A01 ⧸ Ideal.span {C.ρ0 s0}) :=
  LinearMap.mulLeft R (Ideal.Quotient.mk _ (v : C.A01)) ∘ₗ
      (Ideal.quotientMapₐ _ C.ρ1 (C.le1 w hs)).toLinearMap ∘ₗ LinearMap.snd R _ _ -
    (Ideal.quotientMapₐ _ C.ρ0 C.le0).toLinearMap ∘ₗ LinearMap.fst R _ _

include hv hσ hsurj in
/-- **The divisor of a section as a general divisor step** `L_u → L_v`, `v = uw`: for a section
`s = (s₀, s₁)` of `L_w` (`ρ₀ s₀ = w ρ₁ s₁`) with `ρ₀ s₀` regular on the overlap and
`A₁ → A₀₁/(s)` onto, multiplication by `s` is a D3b-2 divisor step with
`K = (A₀/s₀ × A₁/s₁ → A₀₁/s)`. -/
def secDiv : GDiv (C.L u) (C.L v) where
  K0 := (C.A0 ⧸ Ideal.span {s0}) × (C.A1 ⧸ Ideal.span {s1})
  K1 := C.A01 ⧸ Ideal.span {C.ρ0 s0}
  ι0 := LinearMap.prodMap (LinearMap.mulLeft R s0) (LinearMap.mulLeft R s1)
  ι1 := LinearMap.mulLeft R (C.ρ0 s0)
  π0 := LinearMap.prodMap (Ideal.Quotient.mkₐ R _).toLinearMap
    (Ideal.Quotient.mkₐ R _).toLinearMap
  π1 := (Ideal.Quotient.mkₐ R _).toLinearMap
  dK := C.dKs v w hs
  hι := LinearMap.ext fun x => by
    obtain ⟨a, c⟩ := x
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.mulLeft_apply,
      cech2_apply, AlgHom.toLinearMap_apply, map_mul]
    rw [hs, hv]
    ring
  hπ := LinearMap.ext fun x => by
    obtain ⟨a, c⟩ := x
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, cech2_apply, dKs, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.snd_apply, LinearMap.fst_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.quotient_map_mkₐ, map_sub, map_mul]
  inj0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, c⟩ h
    simp only [LinearMap.prodMap_apply, LinearMap.mulLeft_apply, Prod.mk_eq_zero] at h
    rw [C.s0_regular hσ a h.1, C.s1_regular w hs hσ c h.2]; rfl
  inj1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z h => hσ z h
  ex0 := by
    rintro ⟨a, c⟩
    simp only [LinearMap.prodMap_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', Set.mem_range,
      Prod.exists, LinearMap.mulLeft_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', ha⟩, ⟨c', hc⟩⟩
      exact ⟨a', c', by rw [← ha, mul_comm], by rw [← hc, mul_comm]⟩
    · rintro ⟨a', c', ha, hc⟩
      exact ⟨⟨a', by rw [← ha, mul_comm]⟩, ⟨c', by rw [← hc, mul_comm]⟩⟩
  ex1 := by
    intro z
    simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton', Set.mem_range, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq, mul_comm]⟩
    · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq, mul_comm]⟩
  surj0 := by
    rintro ⟨α, β⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective α
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective β
    exact ⟨(a, c), rfl⟩
  h1 := fun z => by
    obtain ⟨c, q, hcq⟩ := hsurj (↑v⁻¹ * z)
    refine ⟨(0, c), ?_⟩
    have hz : z = ↑v * C.ρ1 c + C.ρ0 s0 * (↑v * q) := by
      rw [← mul_left_comm, ← mul_add, ← hcq, ← mul_assoc, Units.mul_inv, one_mul]
    simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, dKs, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.mulLeft_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, map_zero, sub_zero, Ideal.quotient_map_mkₐ]
    rw [hz, map_add, map_mul (Ideal.Quotient.mk _) (C.ρ0 s0),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul,
      add_zero, map_mul]

end P1Cover


/-! ### The two divisor steps of the moving lemma -/

namespace P1Cover

variable {R} (C : P1Cover R) [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]

/-- **The step along `nE`** (`E = V(y)`, the fibre over `∞`): `L_u → L_v = L_u(nE)`,
multiplication by the section `(1, yⁿ)` of `𝒪(nE)`. -/
def eDiv (u v : C.A01ˣ) (n : ℕ) (hv : (v : C.A01) = u * ↑(C.xU ^ n)) :
    GDiv (C.L u) (C.L v) :=
  C.secDiv u v (C.xU ^ n) hv (s0 := 1) (s1 := C.y1 ^ n)
    (by rw [map_one, map_pow, Units.val_pow_eq_pow_val, ← mul_pow]; exact (by
      rw [show (C.xU : C.A01) * C.ρ1 C.y1 = 1 from C.hxy, one_pow]))
    (fun z hz => by rwa [map_one, one_mul] at hz)
    (fun z => ⟨0, z, by rw [map_zero, map_one, one_mul, zero_add]⟩)

/-- **The step along `D = div(s)`** for the moving section `s = (s₀, 1 + y c)` of `L_w`:
`L_u → L_v = L_u ⊗ L_w`. -/
def sDiv (u v w : C.A01ˣ) (hv : (v : C.A01) = u * w) {s0 : C.A0} {c : C.A1}
    (hs : C.ρ0 s0 = ↑w * C.ρ1 (1 + C.y1 * c)) : GDiv (C.L u) (C.L v) :=
  C.secDiv u v w hv hs
    (fun z hz => C.one_add_y_mul_regular01 c z (by
      have hwi : (↑w⁻¹ : C.A01) * ↑w = 1 := Units.inv_mul w
      rw [hs] at hz
      linear_combination (↑w⁻¹ : C.A01) * hz - (C.ρ1 (1 + C.y1 * c) * z) * hwi))
    (fun z => by
      obtain ⟨c', q, h⟩ := C.surj_mod c z
      have hwi : (w : C.A01) * ↑w⁻¹ = 1 := Units.mul_inv w
      exact ⟨c', ↑w⁻¹ * q, by
        rw [h, hs]; linear_combination (-(C.ρ1 (1 + C.y1 * c) * q)) * hwi⟩)

end P1Cover


/-! ### Regression instance: `ℙ¹_R` as a degree-one cover of itself -/

namespace P1Cover

variable {R}

/-- **`ℙ¹_R` itself** (`π = id`, `d = 1`): `A₀ = R[x]`, `A₁ = R[y]`, `A₀₁ = R[x^±]`, `y = x⁻¹`. -/
def self : P1Cover R where
  A0 := R[X]
  A1 := R[X]
  A01 := R[T;T⁻¹]
  ρ0 := Polynomial.toLaurentAlg
  ρ1 := (LaurentPolynomial.invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toAlgHom.comp Polynomial.toLaurentAlg
  x0 := X
  y1 := X
  hxy := by
    simp only [Polynomial.toLaurentAlg_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe,
      AlgHom.coe_coe, Polynomial.toLaurent_X, invert_T, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  d := 1
  e0 := (LinearEquiv.funUnique (Fin 1) R R[X]).symm
  e1 := (LinearEquiv.funUnique (Fin 1) R R[X]).symm
  e01 := (LinearEquiv.funUnique (Fin 1) R R[T;T⁻¹]).symm
  he0 a := funext fun _ => by simp [smul_eq_mul]
  he1 a := funext fun _ => by simp [smul_eq_mul]
  he01 c := funext fun _ => by simp [smul_eq_mul, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  g := 1
  g' := 1
  hgg := Matrix.one_mul 1
  hg'g := Matrix.one_mul 1
  hr0 a := funext fun _ => by simp [iA_apply, Polynomial.toLaurentAlg_apply]
  hr1 a := funext fun _ => by simp [rB_apply, iI_apply, Polynomial.toLaurentAlg_apply]

end P1Cover

end ArithCoh.Deligne
