module

public import RequestProject.Geometry.P1ActualCech
public import RequestProject.Geometry.P1Multiplication

/-!
# Multiplication by standard monomials as actual sheaf morphisms (T8)

For `k j : ℕ` with `j ≤ k`, the standard monomial `X₀^{k-j} X₁^j ∈ Γ(ℙ¹, O(k))` has chart
expressions `x^j` on `U₀` (frame `e₀ = X₀^k`) and `y^{k-j}` on `U₁` (frame `e₁ = X₁^k`).  We
construct the actual morphism of sheaves of modules

  `geomMul n hj : P1Twist R n ⟶ P1Twist R (n + k)`,  `(a, b) ↦ (x^j a, y^{k-j} b)`,

(the multiplication by the monomial), and prove that, under the section identifications, it
induces exactly the Round-2 chain map `P1Cech.mulC0 R R k j`, `P1Cech.mulC1 R R j`
(**T8**, `geometric_multiplication_agrees_with_P1Multiplication`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- The chart function `x^j ∈ Γ(U₀, 𝒪)`. -/
def monoChart₀ (j : ℕ) : Γ(P1Proj R, U₀ R) := (secEquiv₀ R).symm (Polynomial.X ^ j)

/-- The chart function `y^m ∈ Γ(U₁, 𝒪)`. -/
def monoChart₁ (m : ℕ) : Γ(P1Proj R, U₁ R) := (secEquiv₁ R).symm (Polynomial.X ^ m)

variable {R}

lemma secEquiv₀₁_injective : Function.Injective (secEquiv₀₁ R) := (secEquiv₀₁ R).injective

/-- The overlap compatibility of the monomial `X₀^{k-j} X₁^j`: `x^j · x^n = x^{n+k} · y^{k-j}`. -/
lemma monomial_compat (n : ℤ) {k j : ℕ} (hj : j ≤ k) :
    resO inf_le_left (monoChart₀ R j) * (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) =
      (twistUnit R (n + k) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) * resO inf_le_right (monoChart₁ R (k - j)) := by
  apply secEquiv₀₁_injective
  rw [map_mul, map_mul, secEquiv₀₁_res₀, secEquiv₀₁_res₁, secEquiv₀₁_twistUnit,
    secEquiv₀₁_twistUnit, monoChart₀, monoChart₁, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, invert_T,
    ← T_add, ← T_add]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

variable (R)

/-- **Multiplication by the standard monomial `X₀^{k-j} X₁^j`**, an actual morphism of sheaves of
modules `O(n) ⟶ O(n+k)` on `Proj R[X₀,X₁]`. -/
def geomMul (n : ℤ) {k j : ℕ} (hj : j ≤ k) : P1Twist R n ⟶ P1Twist R (n + k) :=
  twoChartHom (monoChart₀ R j) (monoChart₁ R (k - j)) (monomial_compat n hj)

variable {R}

lemma toFinsupp_X_pow_mul (j : ℕ) (p : Polynomial R) :
    (Polynomial.X ^ j * p).toFinsupp = Finsupp.mapDomain (· + j) p.toFinsupp := by
  ext m
  have hinj : Function.Injective (· + j : ℕ → ℕ) := add_left_injective j
  rw [← Polynomial.coeff.eq_1, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Finsupp.mapDomain_apply hinj, Nat.add_sub_cancel]
    rfl
  · rw [Finsupp.mapDomain_notin_range]
    rintro ⟨i, rfl⟩
    exact h (Nat.le_add_left j i)

lemma T_mul_eq_mapDomain (j : ℤ) (η : LaurentPolynomial R) :
    laurentFinsupp R ((T j : LaurentPolynomial R) * η) =
      Finsupp.mapDomain (· + j) (laurentFinsupp R η) := by
  change ((T j : LaurentPolynomial R) * η : LaurentPolynomial R) =
    (Finsupp.mapDomain (· + j) (η : ℤ →₀ R) : LaurentPolynomial R)
  induction η using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapDomain_zero]
  | add f g hf hg => rw [mul_add, Finsupp.mapDomain_add, ← hf, ← hg]
  | single m a =>
    rw [Finsupp.mapDomain_single]
    change (T j : LaurentPolynomial R) * (AddMonoidAlgebra.single m a : LaurentPolynomial R) =
      (AddMonoidAlgebra.single (m + j) a : LaurentPolynomial R)
    rw [single_eq_C_mul_T, single_eq_C_mul_T, mul_left_comm, ← T_add, add_comm]

variable (R)

/-- **(T8, degree 0)** The actual sheaf morphism `geomMul` on `Γ(U₀) × Γ(U₁)` is Round-2's
`mulC0 k j : (f, g) ↦ (x^j f, y^{k-j} g)`. -/
theorem geomMul_C0 (n : ℤ) {k j : ℕ} (hj : j ≤ k) (c : actualC0 R n) :
    cechEquiv₀ R (n + k) ((geomMul R n hj).app (U₀ R) c.1, (geomMul R n hj).app (U₁ R) c.2) =
      P1Cech.mulC0 R R k j (cechEquiv₀ R n c) := by
  obtain ⟨s, t⟩ := c
  have h0 : twistSec₀ R (n + k) ((geomMul R n hj).app (U₀ R) s) =
      Polynomial.X ^ j * twistSec₀ R n s := by
    change secEquiv₀ R (resO _ (resO _ (monoChart₀ R j) * s.1.1)) =
      _ * secEquiv₀ R (resO _ s.1.1)
    rw [map_mul, resO_resO, resO_refl, map_mul, monoChart₀, RingEquiv.apply_symm_apply]
  have h1 : twistSec₁ R (n + k) ((geomMul R n hj).app (U₁ R) t) =
      Polynomial.X ^ (k - j) * twistSec₁ R n t := by
    change secEquiv₁ R (resO _ (resO _ (monoChart₁ R (k - j)) * t.1.2)) =
      _ * secEquiv₁ R (resO _ t.1.2)
    rw [map_mul, resO_resO, resO_refl, map_mul, monoChart₁, RingEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · change polyFinsupp R (twistSec₀ R (n + k) ((geomMul R n hj).app (U₀ R) s)) =
      Finsupp.mapDomain (· + j) (polyFinsupp R (twistSec₀ R n s))
    rw [h0]
    exact toFinsupp_X_pow_mul j _
  · change polyFinsupp R (twistSec₁ R (n + k) ((geomMul R n hj).app (U₁ R) t)) =
      Finsupp.mapDomain (· + (k - j)) (polyFinsupp R (twistSec₁ R n t))
    rw [h1]
    exact toFinsupp_X_pow_mul (k - j) _

/-- **(T8, degree 1)** On `Γ(U₀ ⊓ U₁)`, `geomMul` is Round-2's `mulC1 j : η ↦ x^j η`. -/
theorem geomMul_C1 (n : ℤ) {k j : ℕ} (hj : j ≤ k) (c : actualC1 R n) :
    cechEquiv₁ R (n + k) ((geomMul R n hj).app (U₀ R ⊓ U₁ R) c) =
      P1Cech.mulC1 R R j (cechEquiv₁ R n c) := by
  have h : twistSec₀₁ R (n + k) ((geomMul R n hj).app (U₀ R ⊓ U₁ R) c) =
      T j * twistSec₀₁ R n c := by
    change secEquiv₀₁ R (resO _ (resO _ (monoChart₀ R j) * c.1.1)) =
      _ * secEquiv₀₁ R (resO _ c.1.1)
    rw [map_mul, map_mul, resO_resO]
    congr 1
    rw [show resO _ (monoChart₀ R j) = resO inf_le_left (monoChart₀ R j) from rfl,
      secEquiv₀₁_res₀, monoChart₀, RingEquiv.apply_symm_apply, Polynomial.toLaurent_X_pow]
  change laurentFinsupp R (twistSec₀₁ R (n + k) ((geomMul R n hj).app (U₀ R ⊓ U₁ R) c)) =
    Finsupp.mapDomain (· + (j : ℤ)) (laurentFinsupp R (twistSec₀₁ R n c))
  rw [h]
  exact T_mul_eq_mapDomain (j : ℤ) _

/-- **(T8) The geometric multiplication agrees with Round-2's `P1Multiplication`.**  The
morphism of sheaves `geomMul R n hj : O(n) ⟶ O(n+k)` (multiplication by `X₀^{k-j}X₁^j`) induces,
on the actual standard Čech complexes and under the chart identifications, exactly the Round-2
chain map `(mulC0 k j, mulC1 j)`; and that pair is a chain map (`P1Cech.cechD_comp_mulC0`). -/
theorem geometric_multiplication_agrees_with_P1Multiplication (n : ℤ) {k j : ℕ} (hj : j ≤ k) :
    (∀ c : actualC0 R n, cechEquiv₀ R (n + k)
        ((geomMul R n hj).app (U₀ R) c.1, (geomMul R n hj).app (U₁ R) c.2) =
      P1Cech.mulC0 R R k j (cechEquiv₀ R n c)) ∧
    (∀ c : actualC1 R n, cechEquiv₁ R (n + k) ((geomMul R n hj).app (U₀ R ⊓ U₁ R) c) =
      P1Cech.mulC1 R R j (cechEquiv₁ R n c)) ∧
    P1Cech.cechD R R (n + k) ∘ₗ P1Cech.mulC0 R R k j = P1Cech.mulC1 R R j ∘ₗ P1Cech.cechD R R n :=
  ⟨geomMul_C0 R n hj, geomMul_C1 R n hj, P1Cech.cechD_comp_mulC0 n hj⟩

/-- The geometric multiplication commutes with the geometric Čech differentials (it is a map of
actual Čech complexes, because it is a morphism of sheaves). -/
theorem geomMul_comm_geometricCechD (n : ℤ) {k j : ℕ} (hj : j ≤ k) (c : actualC0 R n) :
    (geomMul R n hj).app (U₀ R ⊓ U₁ R) (geometricCechD R n c) =
      geometricCechD R (n + k) ((geomMul R n hj).app (U₀ R) c.1,
        (geomMul R n hj).app (U₁ R) c.2) := by
  apply (cechEquiv₁ R (n + k)).injective
  rw [geomMul_C1, actualCech_comm, actualCech_comm, geomMul_C0, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, P1Cech.cechD_comp_mulC0 n hj]

end ArithCoh.P1Geom
