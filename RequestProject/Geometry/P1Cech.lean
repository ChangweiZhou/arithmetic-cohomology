module

public import RequestProject.Geometry.P1Laurent
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The standard two-affine Čech complex of `O(n) ⊗ M` on `ℙ¹_R`

**Scope (honest label).**  This file constructs the *standard Čech complex* of the twisting sheaf
`O(n)` (with coefficients in an `R`-module `M`) for the standard affine cover of `ℙ¹_R`:

* `U₀  = Spec R[x]`,  `U∞ = Spec R[y]`,  `U₀∞ = Spec R[x, x⁻¹]`,  `y = x⁻¹`;
* frames `e₀` on `U₀`, `e∞` on `U∞`, with the **fixed convention** `e∞ = x^n e₀` on `U₀∞`
  (i.e. `e₀ = X₀^n`, `e∞ = X₁^n`, `x = X₁/X₀`);
* `Γ(U₀, O(n)⊗M) = M[x] e₀`, `Γ(U∞, O(n)⊗M) = M[y] e∞`, `Γ(U₀∞, O(n)⊗M) = M[x,x⁻¹] e₀`.

The Čech differential is `δ_n (s₀, s∞) = s∞|_{U₀∞} - s₀|_{U₀∞}`, i.e.

  `δ_n (f(x) e₀, g(y) e∞) = (x^n g(x⁻¹) - f(x)) e₀`.

We do **not** identify this complex with derived global sections of a sheaf on a scheme: Mathlib
(at the pinned version) has no line bundle `O(n)` on `Proj`, and no affine-vanishing /
Čech-comparison theorem for quasi-coherent cohomology (see `P1MathlibAudit.lean`).  The objects
below are therefore named `P1Cech.*`, never `RΓ`.

For `M = R` we also prove that the complex is literally the one built from the chart rings
`Polynomial R` and `LaurentPolynomial R` (`ringCechD`, `ringCechD_eq`), where the restriction
maps are the ring maps `R[x] → R[x,x⁻¹]` (`Polynomial.toLaurent`) and `R[y] → R[x,x⁻¹]`,
`y ↦ x⁻¹` (`LaurentPolynomial.invert ∘ Polynomial.toLaurent`), and `R[x,x⁻¹]` is the localization
`R[x]_x` (`LaurentPolynomial.isLocalization`).
-/

@[expose] public section

noncomputable section

namespace ArithCoh.P1Cech

open ArithCoh.P1

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Čech `0`-cochains: `Γ(U₀, O(n)⊗M) × Γ(U∞, O(n)⊗M) = M[x] e₀ × M[y] e∞`. -/
abbrev C0 : Type _ := (ℕ →₀ M) × (ℕ →₀ M)

/-- Čech `1`-cochains: `Γ(U₀∞, O(n)⊗M) = M[x,x⁻¹] e₀`. -/
abbrev C1 : Type _ := ℤ →₀ M

/-- **The Čech differential** `δ_n (f e₀, g e∞) = (x^n g(x⁻¹) - f(x)) e₀`. -/
def cechD (n : ℤ) : C0 M →ₗ[R] C1 M := (-(res0 R M)).coprod (resInf R M n)

variable {R M}

@[simp] lemma cechD_apply (n : ℤ) (f g : ℕ →₀ M) :
    cechD R M n (f, g) = resInf R M n g - res0 R M f := by
  simp [cechD, sub_eq_add_neg, add_comm]

/-- **Coefficient formula for the Čech differential.** -/
lemma cechD_coeff (n : ℤ) (f g : ℕ →₀ M) (k : ℤ) :
    cechD R M n (f, g) k =
      (if k ≤ n then g (n - k).toNat else 0) - (if 0 ≤ k then f k.toNat else 0) := by
  rw [cechD_apply, Finsupp.sub_apply, resInf_apply, res0_apply]

variable (R M)

/-- Čech `H⁰(ℙ¹_R, O(n) ⊗ M) = ker δ_n` (global sections). -/
abbrev H0 (n : ℤ) : Submodule R (C0 M) := LinearMap.ker (cechD R M n)

/-- Čech `H¹(ℙ¹_R, O(n) ⊗ M) = coker δ_n`. -/
abbrev H1 (n : ℤ) : Type _ := C1 M ⧸ LinearMap.range (cechD R M n)

/-- Čech `H²` of a two-set cover: the Čech complex has no `2`-cochains. -/
abbrev H2 : Type := PUnit

variable {R M}

/-- **Kernel criterion.**  `(f, g) ∈ ker δ_n` iff the coefficients match:
`[k ≤ n] g_{n-k} = [0 ≤ k] f_k` for every `k ∈ ℤ`. -/
lemma mem_H0_iff (n : ℤ) (f g : ℕ →₀ M) :
    (f, g) ∈ H0 R M n ↔
      ∀ k : ℤ, (if k ≤ n then g (n - k).toNat else 0) = (if 0 ≤ k then f k.toNat else 0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k
    have := congrArg (fun η => η k) h
    simp only [cechD_coeff, Finsupp.coe_zero, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  · intro h
    ext k
    rw [cechD_coeff, h k, sub_self, Finsupp.coe_zero, Pi.zero_apply]

/-- A global section has `f_j = 0` for `j > n` (`f` has degree `≤ n`). -/
lemma H0_fst_eq_zero {n : ℤ} {f g : ℕ →₀ M} (h : (f, g) ∈ H0 R M n) {j : ℕ} (hj : n < j) :
    f j = 0 := by
  have := (mem_H0_iff n f g).1 h j
  rw [if_neg (by omega), if_pos (by omega)] at this
  simpa using this.symm

/-- A global section has `g_j = 0` for `j > n`. -/
lemma H0_snd_eq_zero {n : ℤ} {f g : ℕ →₀ M} (h : (f, g) ∈ H0 R M n) {j : ℕ} (hj : n < j) :
    g j = 0 := by
  have := (mem_H0_iff n f g).1 h (n - j)
  rw [if_pos (by omega), if_neg (by omega)] at this
  simpa using this

/-- A global section has `g_j = f_{n-j}` for `j ≤ n`. -/
lemma H0_snd_eq_fst {n : ℤ} {f g : ℕ →₀ M} (h : (f, g) ∈ H0 R M n) {j : ℕ} (hj : (j : ℤ) ≤ n) :
    g j = f (n - j).toNat := by
  have := (mem_H0_iff n f g).1 h (n - j)
  rw [if_pos (by omega), if_pos (by omega)] at this
  simpa using this

/-- Monomials `x^k e₀` with `k ≥ 0` are coboundaries: `x^k e₀ = δ_n(-x^k e₀, 0)`. -/
lemma single_mem_range_of_nonneg (n : ℤ) {k : ℤ} (hk : 0 ≤ k) (m : M) :
    Finsupp.single k m ∈ LinearMap.range (cechD R M n) := by
  refine ⟨(-Finsupp.single k.toNat m, 0), ?_⟩
  rw [cechD_apply, map_zero, map_neg, res0_single, zero_sub, neg_neg, Int.toNat_of_nonneg hk]

/-- Monomials `x^k e₀` with `k ≤ n` are coboundaries: `x^k e₀ = x^n y^{n-k} e₀ = δ_n(0, y^{n-k} e∞)`. -/
lemma single_mem_range_of_le (n : ℤ) {k : ℤ} (hk : k ≤ n) (m : M) :
    Finsupp.single k m ∈ LinearMap.range (cechD R M n) := by
  refine ⟨(0, Finsupp.single (n - k).toNat m), ?_⟩
  rw [cechD_apply, map_zero, sub_zero, resInf_single]
  congr 1
  omega

/-- **Membership criterion for the image of `δ_n`.**  A Laurent sum `η` is a Čech coboundary iff
its coefficients in the middle interval `n < k < 0` vanish. -/
theorem mem_range_cechD_iff (n : ℤ) (η : ℤ →₀ M) :
    η ∈ LinearMap.range (cechD R M n) ↔ ∀ k : ℤ, n < k → k < 0 → η k = 0 := by
  constructor
  · rintro ⟨⟨f, g⟩, rfl⟩ k hnk hk0
    rw [cechD_coeff, if_neg (by omega), if_neg (by omega), sub_zero]
  · intro h
    rw [laurent_eq_sum_single η]
    refine Submodule.finsuppSum_mem _ _ _ _ (fun k _ => ?_)
    rcases int_trichotomy n k with hk | hk | ⟨hk1, hk2⟩
    · exact single_mem_range_of_nonneg n hk _
    · exact single_mem_range_of_le n hk _
    · rw [h k hk1 hk2, Finsupp.single_zero]
      exact Submodule.zero_mem _

/-! ### Comparison with the actual chart rings (`M = R`) -/

section Ring

open Polynomial LaurentPolynomial

variable (R)

/-- The Čech differential built from the chart rings: for `f ∈ R[x] = Γ(U₀, O)` and
`g ∈ R[y] = Γ(U∞, O)`, `δ_n(f, g) = T^n · g(T⁻¹) - f(T) ∈ R[T;T⁻¹] = Γ(U₀∞, O)`. -/
def ringCechD (n : ℤ) : R[X] × R[X] →ₗ[R] R[T;T⁻¹] :=
  (-(Polynomial.toLaurentAlg (R := R)).toLinearMap).coprod
    ((LinearMap.mulLeft R (T n : R[T;T⁻¹])) ∘ₗ (invert (R := R)).toLinearMap ∘ₗ
      (Polynomial.toLaurentAlg (R := R)).toLinearMap)

variable {R}

lemma ringCechD_apply (n : ℤ) (f g : R[X]) :
    ringCechD R n (f, g) = T n * invert (toLaurent g) - toLaurent f := by
  simp [ringCechD, sub_eq_add_neg, add_comm]

/-- **The ring-level Čech complex is the coefficient model.**  Under the identifications
`R[X] ≅ ℕ →₀ R` (`Polynomial.toFinsupp`) and `R[T;T⁻¹] = ℤ →₀ R` (definitional), the differential
`f, g ↦ T^n g(T⁻¹) - f(T)` is `cechD R R n`. -/
theorem ringCechD_eq (n : ℤ) (f g : R[X]) :
    (ringCechD R n (f, g) : ℤ →₀ R) = cechD R R n (f.toFinsupp, g.toFinsupp) := by
  have hf : ∀ f : R[X], (ringCechD R n (f, 0) : ℤ →₀ R) = cechD R R n (f.toFinsupp, 0) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      have e1 : ((p + q, 0) : R[X] × R[X]) = (p, 0) + (q, 0) := by simp
      have e2 : (((p + q).toFinsupp, 0) : C0 R) = (p.toFinsupp, 0) + (q.toFinsupp, 0) := by
        simp [Polynomial.toFinsupp_add]
      rw [e1, e2, map_add, map_add, ← hp, ← hq]
    | monomial j r =>
      rw [ringCechD_apply, cechD_apply]
      simp only [map_zero, mul_zero, zero_sub, toLaurent_C_mul_T, toFinsupp_monomial, res0_single]
      rw [← single_eq_C_mul_T]
  have hg : ∀ g : R[X], (ringCechD R n (0, g) : ℤ →₀ R) = cechD R R n (0, g.toFinsupp) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      have e1 : ((0, p + q) : R[X] × R[X]) = (0, p) + (0, q) := by simp
      have e2 : ((0, (p + q).toFinsupp) : C0 R) = (0, p.toFinsupp) + (0, q.toFinsupp) := by
        simp [Polynomial.toFinsupp_add]
      rw [e1, e2, map_add, map_add, ← hp, ← hq]
    | monomial j r =>
      rw [ringCechD_apply, cechD_apply]
      simp only [map_zero, sub_zero, toLaurent_C_mul_T, toFinsupp_monomial, resInf_single,
        map_mul, invert_C, invert_T]
      rw [mul_left_comm, ← T_add, ← single_eq_C_mul_T, sub_eq_add_neg]
  have e1 : ((f, g) : R[X] × R[X]) = (f, 0) + (0, g) := by simp
  have e2 : ((f.toFinsupp, g.toFinsupp) : C0 R) = (f.toFinsupp, 0) + (0, g.toFinsupp) := by simp
  rw [e1, e2, map_add, map_add, ← hf, ← hg]

end Ring

end ArithCoh.P1Cech
