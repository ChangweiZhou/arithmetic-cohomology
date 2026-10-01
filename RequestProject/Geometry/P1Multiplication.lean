module

public import RequestProject.Geometry.P1ArithmeticCohomology
public import RequestProject.Arith.ConeNaturality

/-!
# Monomial multiplication maps `O(n) → O(n+k)` and naturality of the `ℙ¹` duality

For `k j : ℕ` with `j ≤ k`, the global section `s = x^j e₀ = y^{k-j} e∞` of `O(k)` induces the
multiplication map `·s : O(n) → O(n+k)`.  On the standard Čech complexes it is

* on `C⁰`: `(f e₀, g e∞) ↦ (x^j f e₀, y^{k-j} g e∞)`,
* on `C¹`: `η e₀ ↦ x^j η e₀`,

and it is a chain map (`cechD_comp_mulC0`).  We obtain the induced maps on Čech cohomology
(`mulH0`, `mulH1`), transport them to the finite representatives `P_n → P_{n+k}`
(`mulP0`, `mulP1`), and instantiate the abstract naturality theorem G12
(`p1_multiplication_natural`): the geometric duality characters intertwine `(·s)_*` on compact
cohomology with `(·s)^*` on the codifferent-dual side.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.P1Cech

open ArithCoh.P1

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Multiplication by `x^j e₀ = y^{k-j} e∞` on `C⁰`: `(f, g) ↦ (x^j f, y^{k-j} g)`. -/
def mulC0 (k j : ℕ) : C0 M →ₗ[R] C0 M :=
  LinearMap.prodMap (Finsupp.lmapDomain M R (· + j)) (Finsupp.lmapDomain M R (· + (k - j)))

/-- Multiplication by `x^j` on `C¹`. -/
def mulC1 (j : ℕ) : C1 M →ₗ[R] C1 M := Finsupp.lmapDomain M R (· + (j : ℤ))

variable {R M}

/-- **Multiplication by a monomial section is a chain map** `Č(O(n)) → Č(O(n+k))`. -/
theorem cechD_comp_mulC0 (n : ℤ) {k j : ℕ} (hj : j ≤ k) :
    cechD R M (n + k) ∘ₗ mulC0 R M k j = mulC1 R M j ∘ₗ cechD R M n := by
  apply LinearMap.prod_ext
  · apply Finsupp.lhom_ext
    intro a m
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, mulC0, mulC1, LinearMap.prodMap_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cechD_apply,
      map_zero, res0_single, zero_sub]
    rw [← Finsupp.single_neg, ← Finsupp.single_neg, Finsupp.mapDomain_single]
    congr 1
  · apply Finsupp.lhom_ext
    intro b m
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, mulC0, mulC1, LinearMap.prodMap_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cechD_apply,
      map_zero, resInf_single, sub_zero]
    congr 1
    push_cast [Nat.cast_sub hj]; ring

variable (R M)

/-- The induced map `H⁰(O(n)) → H⁰(O(n+k))`. -/
def mulH0 (n : ℤ) {k j : ℕ} (hj : j ≤ k) : H0 R M n →ₗ[R] H0 R M (n + k) :=
  (mulC0 R M k j).restrict (by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    rw [← LinearMap.comp_apply, cechD_comp_mulC0 n hj, LinearMap.comp_apply, hs, map_zero])

/-- The induced map `H¹(O(n)) → H¹(O(n+k))`. -/
def mulH1 (n : ℤ) {k j : ℕ} (hj : j ≤ k) : H1 R M n →ₗ[R] H1 R M (n + k) :=
  Submodule.mapQ _ _ (mulC1 R M j) (by
    rintro _ ⟨s, rfl⟩
    exact ⟨mulC0 R M k j s, by rw [← LinearMap.comp_apply, cechD_comp_mulC0 n hj]; rfl⟩)

variable {R M}

/-- On the monomial basis: `x^i ↦ x^{i+j}` on global sections. -/
lemma mulH0_fst (n : ℤ) {k j : ℕ} (hj : j ≤ k) (s : H0 R M n) :
    (mulH0 R M n hj s : C0 M).1 = Finsupp.mapDomain (· + j) (s : C0 M).1 := rfl

/-- On representatives: `[η] ↦ [x^j η]`. -/
lemma mulH1_mk (n : ℤ) {k j : ℕ} (hj : j ≤ k) (η : C1 M) :
    mulH1 R M n hj (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (Finsupp.mapDomain (· + (j : ℤ)) η) := rfl

variable (R)

/-- The multiplication map on the degree-0 term of the finite representatives. -/
def mulP0 (n : ℤ) {k j : ℕ} (hj : j ≤ k) : Pn0 R n →ₗ[R] Pn0 R (n + k) :=
  (h0Equiv R R (n + k)).toLinearMap ∘ₗ mulH0 R R n hj ∘ₗ (h0Equiv R R n).symm.toLinearMap

/-- The multiplication map on the degree-1 term of the finite representatives. -/
def mulP1 (n : ℤ) {k j : ℕ} (hj : j ≤ k) : Pn1 R n →ₗ[R] Pn1 R (n + k) :=
  (h1Equiv R R (n + k)).toLinearMap ∘ₗ mulH1 R R n hj ∘ₗ (h1Equiv R R n).symm.toLinearMap

/-- The multiplication maps form a commuting square of finite representatives. -/
lemma mulP_square (n : ℤ) {k j : ℕ} (hj : j ≤ k) :
    PnD R R (n + k) ∘ₗ mulP0 R n hj = mulP1 R n hj ∘ₗ PnD R R n := by
  simp [PnD]

variable [Module.Free ℤ R] [Module.Finite ℤ R] [TopologicalSpace R]

/-- **(G12 for `ℙ¹`) Naturality of the geometric duality under monomial multiplication
`·x^j : O(n) → O(n+k)`.**  The Round-1 duality characters for `P_{n+k}` and `P_n` intertwine the
induced map on compact cohomology with the induced map on the codifferent-dual side. -/
theorem p1_multiplication_natural (n : ℤ) {k j : ℕ} (hj : j ≤ k) :
    (∀ (s : RevH1 R (PnD R R (n + k))) (w : p1H1cmp R n),
      (compactCone_pontryagin_duality_h1 R (PnD R R (n + k))).symm s
          (h1cmpMap R (mulP0 R n hj) (mulP1 R n hj) (mulP_square R n hj) w) =
        (compactCone_pontryagin_duality_h1 R (PnD R R n)).symm
          (revH1Map R (mulP0 R n hj) (mulP1 R n hj) (mulP_square R n hj) s) w) ∧
    (∀ (r : RevH0 R (PnD R R (n + k))) (w : p1H2cmp R n),
      (compactCone_pontryagin_duality_h2 R (PnD R R (n + k))).symm r
          (h2cmpMap R (mulP0 R n hj) (mulP1 R n hj) (mulP_square R n hj) w) =
        (compactCone_pontryagin_duality_h2 R (PnD R R n)).symm
          (revH0Map R (mulP0 R n hj) (mulP1 R n hj) (mulP_square R n hj) r) w) :=
  compactCone_pontryagin_duality_natural R _ _ (mulP_square R n hj)

end ArithCoh.P1Cech
