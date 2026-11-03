import RequestProject.Deligne.Degree

/-!
# The local symbol: Weil reciprocity in determinant form (worker H, 3b)

* `localSymbol`: for coprime regular `a`, `b` in an `R`-algebra `A` (`u a + v b = 1`) with
  `A/(a)`, `A/(b)` finite projective of ranks `p`, `q`, the two filtrations
  `0 → A/(a) →(b·) A/(ab) → A/(b) → 0` and `0 → A/(b) →(a·) A/(ab) → A/(a) → 0` give
  `N_{A/(b)}(a) · (α ∧ β) = (−1)^{pq} N_{A/(a)}(b) · (β ∧ α)` in `⋀(A/(ab))`.
  Proof: the sections `[z] ↦ [a u z]`, `[z] ↦ [b v z]` (CRT idempotents) and graded
  commutativity (`mul_comm_graded`). Over any commutative ring.
* **`P1Cover.commΔ_coprime`**: D3d-2c's commutation constant of two moving sections with disjoint
  divisors is `commΔ σ τ = (−1)^{deg σ · deg τ} N_σ(τ₀) N_τ(σ₀)⁻¹ · swap` (stated without
  inverses). This is the computation of the local symbol that D3d-2c left implicit.
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne

section LocalSymbol
variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  (a b : A) (ha : ∀ x, a * x = 0 → x = 0) (hb : ∀ x, b * x = 0 → x = 0) {u v : A}
  (huv : u * a + v * b = 1)

lemma span_mul_comm' : Ideal.span {b * a} = Ideal.span {a * b} := by rw [mul_comm]

/-- `A/(ba) ≃ A/(ab)`. -/
abbrev quotSwap : (A ⧸ Ideal.span {b * a}) →ₗ[R] (A ⧸ Ideal.span {a * b}) :=
  (Ideal.quotientEquivAlgOfEq R (span_mul_comm' a b)).toLinearMap

lemma quotSwap_mk (x : A) : quotSwap (R := R) a b (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  Ideal.quotientEquivAlgOfEq_mk (R₁ := R) (span_mul_comm' a b) x

include huv in
/-- The section `[z] ↦ [a u z]` of `A/(ba) → A/(b)`. -/
lemma crtSec_spec : redQ (R := R) (b * a) b ⟨a, by ring⟩ ∘ₗ mulQ b (a * u) (b * a) ⟨u, by ring⟩ =
    LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.comp_apply, mulQ_mk, redQ_mk, LinearMap.id_apply, Ideal.Quotient.eq,
    Ideal.mem_span_singleton']
  exact ⟨-(v * z), by linear_combination (-z) * huv⟩

include huv in
lemma crtSec_mul : quotSwap (R := R) a b ∘ₗ mulQ b (a * u) (b * a) ⟨u, by ring⟩ ∘ₗ
    LinearMap.mulLeft R (Ideal.Quotient.mk (Ideal.span {b}) a) =
      mulQ (R := R) b a (a * b) ⟨1, by ring⟩ := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, mulQ_mk,
    quotSwap_mk, mulQ_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨-(v * z), by linear_combination (-(a * z)) * huv⟩

lemma swap_inc : quotSwap (R := R) a b ∘ₗ mulQ a b (b * a) ⟨1, by ring⟩ =
    mulQ (R := R) a b (a * b) ⟨1, by ring⟩ := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.comp_apply, mulQ_mk, quotSwap_mk, mulQ_mk]

include huv in
lemma crtSec_mul' : mulQ a (b * v) (a * b) ⟨v, by ring⟩ ∘ₗ
    LinearMap.mulLeft R (Ideal.Quotient.mk (Ideal.span {a}) b) =
      mulQ (R := R) a b (a * b) ⟨1, by ring⟩ := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, mulQ_mk, mulQ_mk,
    Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨-(u * z), by linear_combination (-(b * z)) * huv⟩

variable [Module.Finite R (A ⧸ Ideal.span {a})] [Module.Projective R (A ⧸ Ideal.span {a})]
  [Module.Finite R (A ⧸ Ideal.span {b})] [Module.Projective R (A ⧸ Ideal.span {b})]
  {p q : ℕ} (hpa : HasRank (R := R) (A ⧸ Ideal.span {a}) p)
  (hqb : HasRank (R := R) (A ⧸ Ideal.span {b}) q)

include ha hb huv in
/-- **The local symbol (Weil reciprocity in determinant form)**: for coprime regular `a`, `b`,
the two filtrations `A/(a) ⊂ A/(ab)` and `A/(b) ⊂ A/(ab)` give
`N_{(b)}(a) · (α ∧ β) = (−1)^{pq} N_{(a)}(b) · (β ∧ α)`. -/
theorem localSymbol (α : ⋀[R]^p (A ⧸ Ideal.span {a})) (β : ⋀[R]^q (A ⧸ Ideal.span {b})) :
    Nm hqb (Ideal.Quotient.mk _ a) • ((map (p + q) (quotSwap (R := R) a b)
      (detMulEquiv (ses_mulQ_redQ (R := R) a b hb) hpa hqb (α ⊗ₜ β)) : ⋀[R]^(p + q) _) :
        ExteriorAlgebra R (A ⧸ Ideal.span {a * b})) =
    ((-1 : R) ^ (p * q) * Nm hpa (Ideal.Quotient.mk _ b)) •
      ((detMulEquiv (ses_mulQ_redQ (R := R) b a ha) hqb hpa (β ⊗ₜ α) : ⋀[R]^(q + p) _) :
        ExteriorAlgebra R (A ⧸ Ideal.span {a * b})) := by
  have hs := crtSec_spec (R := R) a b huv
  have hs' := crtSec_spec (R := R) b a (show v * b + u * a = 1 by rw [add_comm]; exact huv)
  rw [detMulEquiv_apply_eq _ _ _ _ hs, detMulEquiv_apply_eq _ _ _ _ hs', detMul_tmul,
    detMul_tmul, coe_map_wedge, wedge_coe]
  have h1 : exteriorPower.map p (quotSwap (R := R) a b)
      (exteriorPower.map p (mulQ (R := R) a b (b * a) ⟨1, by ring⟩) α) =
      exteriorPower.map p (mulQ (R := R) a b (a * b) ⟨1, by ring⟩) α := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, swap_inc]
  have h2 : Nm hqb (Ideal.Quotient.mk _ a) • exteriorPower.map q (quotSwap (R := R) a b)
      (exteriorPower.map q (mulQ (R := R) b (a * u) (b * a) ⟨u, by ring⟩) β) =
      exteriorPower.map q (mulQ (R := R) b a (a * b) ⟨1, by ring⟩) β := by
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, Nm_spec, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      LinearMap.comp_assoc, crtSec_mul a b huv]
  have h3 : Nm hpa (Ideal.Quotient.mk _ b) •
      exteriorPower.map p (mulQ (R := R) a (b * v) (a * b) ⟨v, by ring⟩) α =
      exteriorPower.map p (mulQ (R := R) a b (a * b) ⟨1, by ring⟩) α := by
    rw [← LinearMap.map_smul, Nm_spec, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      crtSec_mul' a b huv]
  rw [← mul_smul_comm, ← Submodule.coe_smul, h2, h1, mul_smul, ← mul_smul_comm, ← Submodule.coe_smul,
    h3, mul_comm_graded]

end LocalSymbol

namespace P1Cover
variable {R : Type u} [CommRing R] {C : P1Cover R} [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- **Weil reciprocity in determinant form on a `P1Cover`**: for moving sections `σ`, `τ` with
disjoint divisors (`a σ₀ + b τ₀ = 1` in `A₀`), D3d-2c's commutation constant `commΔ σ τ` is
`(−1)^{deg σ · deg τ} N_σ(τ₀) N_τ(σ₀)⁻¹` times the swap. -/
theorem commΔ_coprime {z w : C.A01ˣ} (σ : C.MovSec z) (τ : C.MovSec w) {a b : C.A0}
    (hab : a * σ.s0 + b * τ.s0 = 1) (α : σ.Δ) (β : τ.Δ) :
    Nm τ.hd (Ideal.Quotient.mk _ σ.s0) • commΔ σ τ (α ⊗ₜ β) =
      ((-1 : R) ^ (σ.d * τ.d) * Nm σ.hd (Ideal.Quotient.mk _ τ.s0)) • (β ⊗ₜ α) := by
  apply (mulΔ τ σ).injective
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, commΔ, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [Submodule.coe_smul, Submodule.coe_smul]
  exact localSymbol (R := R) σ.s0 τ.s0 (C.mov_regular z σ.hs) (C.mov_regular w τ.hs) hab
    σ.hd τ.hd α β

end P1Cover
end ArithCoh.Deligne
