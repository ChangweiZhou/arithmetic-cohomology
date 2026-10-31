import RequestProject.Deligne.TwoTermDet

/-!
# Functoriality of the determinant of quasi-isomorphisms

Deligne §1.1 (D1). For two-term perfect complexes and quasi-isomorphisms `f : K → L`,
`g : L → M`, the composite is a quasi-isomorphism (`IsQIso.comp`), and the cone isomorphisms
satisfy a cocycle identity (`conePhi_cocycle`). This identity is proved in the exterior algebra
of `V = P¹ × Q⁰ × S⁰`, where the two ways of decomposing a top-degree element are compared.
After the rank sign `(-1)^{q₀(p₀+1)}` is included (`detQ`), the induced isomorphisms
of determinants are **strictly functorial**: `detQ (g ∘ f) = detQ g ∘ detQ f`
(`detQ_comp`), `detQ id = id`, and `detQ` is homotopy invariant.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### Signs -/

lemma neg_one_pow_congr {m n : ℕ} (h : (m : ZMod 2) = n) : (-1 : R) ^ m = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n),
    (ZMod.natCast_eq_natCast_iff' m n 2).mp h]

lemma neg_one_pow_mul_self (n : ℕ) : (-1 : R) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ### Lines -/

section Lines

variable {L A : Type*} [AddCommGroup L] [Module R L] [Module.Invertible R L]
  [AddCommGroup A] [Module R A]

/-- An invertible module is "faithful for tensors": `x ⊗ u = x ⊗ u'` for all `x` forces `u = u'`. -/
lemma cancel_line {u u' : A} (h : ∀ x : L, x ⊗ₜ[R] u = x ⊗ₜ[R] u') : u = u' := by
  have : LinearMap.toSpanSingleton R A u = LinearMap.toSpanSingleton R A u' := by
    apply (lTE L R A).injective
    refine TensorProduct.ext' fun x r => ?_
    rw [lTE_apply, lTE_apply, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      tmul_smul, tmul_smul, h]
  simpa using LinearMap.congr_fun this 1

end Lines

/-! ### The abstract composition law -/

section Abstract

variable {A0 A1 B0 B1 C0 C1 : Type*} [AddCommGroup A0] [Module R A0] [AddCommGroup A1]
  [Module R A1] [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [Module.Invertible R A1] [Module.Invertible R B0] [Module.Invertible R B1]

/-- `a ⊗ (b₁ ⊗ c₀) ↦ Φ(b₁ ⊗ a) ⊗ c₀`, reassociated. -/
def cocF1 (Φ : B1 ⊗[R] A0 ≃ₗ[R] A1 ⊗[R] B0) : A0 ⊗[R] (B1 ⊗[R] C0) →ₗ[R] A1 ⊗[R] (B0 ⊗[R] C0) :=
  (TensorProduct.assoc R A1 B0 C0).toLinearMap ∘ₗ
    LinearMap.rTensor C0 (Φ.toLinearMap ∘ₗ (TensorProduct.comm R A0 B1).toLinearMap) ∘ₗ
    (TensorProduct.assoc R A0 B1 C0).symm.toLinearMap

/-- `(a₁ ⊗ c₀) ⊗ b₀ ↦ a₁ ⊗ (b₀ ⊗ c₀)`. -/
def cocF2 : (A1 ⊗[R] C0) ⊗[R] B0 →ₗ[R] A1 ⊗[R] (B0 ⊗[R] C0) :=
  LinearMap.lTensor A1 (TensorProduct.comm R C0 B0).toLinearMap ∘ₗ
    (TensorProduct.assoc R A1 C0 B0).toLinearMap

omit [Module.Invertible R A1] [Module.Invertible R B0] [Module.Invertible R B1] in
lemma cocF1_tmul (Φ : B1 ⊗[R] A0 ≃ₗ[R] A1 ⊗[R] B0) (a : A0) (b : B1) (c : C0) :
    cocF1 Φ (a ⊗ₜ (b ⊗ₜ c)) = TensorProduct.assoc R A1 B0 C0 (Φ (b ⊗ₜ a) ⊗ₜ c) := by
  simp [cocF1]

omit [Module.Invertible R A1] [Module.Invertible R B0] [Module.Invertible R B1] in
lemma cocF2_tmul (a : A1) (c : C0) (b : B0) :
    cocF2 (R := R) ((a ⊗ₜ c) ⊗ₜ b) = a ⊗ₜ (b ⊗ₜ c) := by
  simp [cocF2]

/-- **The composition law for lines.** If `Φ, Γ, Θ` satisfy the cocycle identity with sign `s`,
and `ψ, χ, Ψ` are the transports of `φ` along `Φ`, of `ψ` along `Γ`, and of `φ` along `Θ`,
then `χ = s • Ψ`. -/
theorem comp_of_cocycle (Φ : B1 ⊗[R] A0 ≃ₗ[R] A1 ⊗[R] B0) (Γ : C1 ⊗[R] B0 ≃ₗ[R] B1 ⊗[R] C0)
    (Θ : C1 ⊗[R] A0 ≃ₗ[R] A1 ⊗[R] C0) (s : R)
    (hcoc : ∀ c a b, cocF1 Φ (a ⊗ₜ Γ (c ⊗ₜ b)) = s • cocF2 (Θ (c ⊗ₜ a) ⊗ₜ b))
    (φ : A1 →ₗ[R] A0) (ψ : B1 →ₗ[R] B0) (χ : C1 →ₗ[R] C0) (Ψ : C1 →ₗ[R] C0)
    (hψ : ∀ γ β, γ ⊗ₜ ψ β = Φ (β ⊗ₜ φ γ)) (hχ : ∀ β ε, β ⊗ₜ χ ε = Γ (ε ⊗ₜ ψ β))
    (hΨ : ∀ γ ε, γ ⊗ₜ Ψ ε = Θ (ε ⊗ₜ φ γ)) : χ = s • Ψ := by
  -- step 1: `(ψ ⊗ id) (Γ (ε ⊗ δ)) = δ ⊗ χ ε`
  have step1 : ∀ ε δ, LinearMap.rTensor C0 ψ (Γ (ε ⊗ₜ δ)) = δ ⊗ₜ χ ε := by
    intro ε δ
    apply cancel_line (R := R) (L := B1)
    intro β
    have hG : ∀ w : B1 ⊗[R] C0, β ⊗ₜ[R] LinearMap.rTensor C0 ψ w =
        TensorProduct.leftComm R B0 B1 C0 (ψ β ⊗ₜ[R] w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        rw [LinearMap.rTensor_tmul, TensorProduct.leftComm_tmul]
        have := line_swap_map (R := R) ψ β b
        have h2 := congrArg (fun z => TensorProduct.assoc R B1 B0 C0 (z ⊗ₜ c)) this
        simpa using h2
      | add w w' hw hw' => rw [map_add, tmul_add, hw, hw', tmul_add, map_add]
    rw [hG]
    have hsw := line_swap_map (R := R) (Γ.toLinearMap ∘ₗ TensorProduct.mk R C1 B0 ε) (ψ β) δ
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe] at hsw
    rw [hsw, ← hχ, TensorProduct.leftComm_tmul]
  -- step 2: the cocycle identity at `a = φ γ`
  have step2 : ∀ γ δ ε, γ ⊗ₜ (δ ⊗ₜ χ ε) = s • (γ ⊗ₜ (δ ⊗ₜ Ψ ε) : A1 ⊗[R] (B0 ⊗[R] C0)) := by
    intro γ δ ε
    have h1 : ∀ w : B1 ⊗[R] C0, cocF1 Φ (φ γ ⊗ₜ w) = γ ⊗ₜ LinearMap.rTensor C0 ψ w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => rw [cocF1_tmul, ← hψ, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul]
      | add w w' hw hw' => rw [tmul_add, map_add, hw, hw', map_add, tmul_add]
    have := hcoc ε (φ γ) δ
    rw [h1, step1, ← hΨ, cocF2_tmul] at this
    exact this
  ext ε
  apply cancel_line (R := R) (L := B0)
  intro δ
  apply cancel_line (R := R) (L := A1)
  intro γ
  rw [LinearMap.smul_apply, tmul_smul, tmul_smul, step2]

end Abstract

/-! ### More vanishing lemmas -/

section Vanish

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]

/-- Vanishing with a factor `Y` in the middle: `(⋀i)α ∧ Y ∧ (⋀g')γ = (⋀i)α ∧ Y ∧ (⋀g)γ`. -/
theorem wedge_map_indep_mid {a c k : ℕ} (hA : HasRank (R := R) A a) (i : A →ₗ[R] B)
    (g g' : C →ₗ[R] B) (hg : ∀ v, ∃ t, g' v = g v + i t) (α : ⋀[R]^a A) (Y : ⋀[R]^k B)
    (γ : ⋀[R]^c C) :
    ((map a i α : ⋀[R]^a B) : ExteriorAlgebra R B) * (Y : ExteriorAlgebra R B) *
        (map c g' γ : ⋀[R]^c B) =
      ((map a i α : ⋀[R]^a B) : ExteriorAlgebra R B) * (Y : ExteriorAlgebra R B) *
        (map c g γ : ⋀[R]^c B) := by
  have h := congrArg Subtype.val (wedge_map_indep i hA g g' hg α γ)
  rw [wedge_coe, wedge_coe] at h
  rw [mul_assoc, mul_assoc, mul_comm_graded Y (map c g' γ), mul_comm_graded Y (map c g γ),
    mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, h]

/-- Vanishing with a factor `Y` in the middle and the top factor on the right. -/
theorem wedge_map_indep_right_mid {a c k : ℕ} (hA : HasRank (R := R) A a) (i : A →ₗ[R] B)
    (g g' : C →ₗ[R] B) (hg : ∀ v, ∃ t, g' v = g v + i t) (γ : ⋀[R]^c C) (Y : ⋀[R]^k B)
    (α : ⋀[R]^a A) :
    ((map c g' γ : ⋀[R]^c B) : ExteriorAlgebra R B) * (Y : ExteriorAlgebra R B) *
        (map a i α : ⋀[R]^a B) =
      ((map c g γ : ⋀[R]^c B) : ExteriorAlgebra R B) * (Y : ExteriorAlgebra R B) *
        (map a i α : ⋀[R]^a B) := by
  have h := wedge_map_indep_right hA i g g' hg γ α
  rw [mul_assoc, mul_assoc, mul_comm_graded Y (map a i α), mul_smul_comm, mul_smul_comm,
    ← mul_assoc, ← mul_assoc, h]

omit [Module.Finite R A] [Module.Projective R A] in
lemma map_neg_pow (n : ℕ) (f : A →ₗ[R] B) (x : ⋀[R]^n A) :
    map n (-f) x = (-1 : R) ^ n • map n f x := by
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    have : ((-f) ∘ u) = fun j => (-1 : R) • (f ∘ u) j := by funext j; simp
    have h2 := (exteriorPower.ιMulti R n (M := B)).toMultilinearMap.map_smul_univ
      (fun _ => (-1 : R)) (f ∘ u)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [this]
    exact h2
  | zero => simp
  | add x x' _ _ h h' => rw [map_add, map_add, h, h', smul_add]
  | smul c x _ h => rw [map_smul, map_smul, h, smul_comm]

end Vanish

/-! ### Composition of quasi-isomorphisms -/

section Comp

variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {d'' : S0 →ₗ[R] S1}
  {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1} {g0 : Q0 →ₗ[R] S0} {g1 : Q1 →ₗ[R] S1}

lemma IsQIso.comm (hq : IsQIso d d' f0 f1) (x : P0) : f1 (d x) = d' (f0 x) := by
  have := hq.exact.apply_apply_eq_zero x
  simpa [sub_eq_zero] using this

/-- **The composite of quasi-isomorphisms is a quasi-isomorphism.** -/
theorem IsQIso.comp (hf : IsQIso d d' f0 f1) (hg : IsQIso d' d'' g0 g1) :
    IsQIso d d'' (g0 ∘ₗ f0) (g1 ∘ₗ f1) where
  inj x y hxy := by
    have h1 : d x = d y := congrArg Prod.fst hxy
    have h2 : g0 (f0 x) = g0 (f0 y) := congrArg Prod.snd hxy
    have h3 : f0 x = f0 y := hg.inj (by
      simp only [coneIn_apply, Prod.mk.injEq]
      exact ⟨by rw [← hf.comm, ← hf.comm, h1], h2⟩)
    exact hf.inj (by simp [h1, h3])
  exact := by
    intro y
    constructor
    · intro hy
      simp only [coneOut_apply, LinearMap.comp_apply, sub_eq_zero] at hy
      obtain ⟨q, hq⟩ := (hg.exact (f1 y.1, y.2)).mp (by simp [hy])
      simp only [coneIn_apply, Prod.mk.injEq] at hq
      obtain ⟨x, hx⟩ := (hf.exact (y.1, q)).mp (by simp [hq.1])
      simp only [coneIn_apply, Prod.mk.injEq] at hx
      refine ⟨x, ?_⟩
      ext
      · simp [hx.1]
      · simp [hx.2, hq.2]
    · rintro ⟨x, rfl⟩
      simp [hf.comm, hg.comm]
  surj z := by
    obtain ⟨⟨w, s⟩, hws⟩ := hg.surj z
    obtain ⟨⟨y, q⟩, hyq⟩ := hf.surj w
    refine ⟨(y, s + g0 q), ?_⟩
    simp only [coneOut_apply] at hws hyq
    simp only [coneOut_apply, LinearMap.comp_apply, map_add, ← hg.comm]
    rw [← hws, ← hyq, map_sub]
    abel

/-! #### The ambient module `V = P¹ × (Q⁰ × S⁰)` -/

variable (P1 Q0 S0) in
/-- `P¹ → V`. -/
def cE1 : P1 →ₗ[R] P1 × (Q0 × S0) := LinearMap.inl R P1 (Q0 × S0)
variable (P1 Q0 S0) in
/-- `Q⁰ → V`. -/
def cEQ : Q0 →ₗ[R] P1 × (Q0 × S0) := LinearMap.inr R P1 (Q0 × S0) ∘ₗ LinearMap.inl R Q0 S0
variable (P1 Q0 S0) in
/-- `S⁰ → V`. -/
def cES : S0 →ₗ[R] P1 × (Q0 × S0) := LinearMap.inr R P1 (Q0 × S0) ∘ₗ LinearMap.inr R Q0 S0
variable (P1 Q0 S0) in
/-- `P¹ × Q⁰ → V`. -/
def cJ1 : P1 × Q0 →ₗ[R] P1 × (Q0 × S0) := LinearMap.prodMap LinearMap.id (LinearMap.inl R Q0 S0)
variable (P1 Q0 S0) in
/-- `P¹ × S⁰ → V`. -/
def cI13 : P1 × S0 →ₗ[R] P1 × (Q0 × S0) := LinearMap.prodMap LinearMap.id (LinearMap.inr R Q0 S0)
/-- `Q¹ × S⁰ → V`, `(z, s) ↦ (σ_f z, s)`. -/
def cJ2 (σf : Q1 →ₗ[R] P1 × Q0) : Q1 × S0 →ₗ[R] P1 × (Q0 × S0) :=
  cJ1 P1 Q0 S0 ∘ₗ σf ∘ₗ LinearMap.fst R Q1 S0 + cES P1 Q0 S0 ∘ₗ LinearMap.snd R Q1 S0
variable (P1) in
/-- `κ : Q⁰ → V`, `q ↦ (0, −q, g₀ q)`. -/
def cK (g0 : Q0 →ₗ[R] S0) : Q0 →ₗ[R] P1 × (Q0 × S0) := cES P1 Q0 S0 ∘ₗ g0 - cEQ P1 Q0 S0
/-- The composite section `ε ↦ (a a' ε, b' ε + g₀ b a' ε)`. -/
def cSgf (σf : Q1 →ₗ[R] P1 × Q0) (σg : S1 →ₗ[R] Q1 × S0) (g0 : Q0 →ₗ[R] S0) :
    S1 →ₗ[R] P1 × S0 :=
  (LinearMap.fst R P1 Q0 ∘ₗ σf ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ σg).prod
    (LinearMap.snd R Q1 S0 ∘ₗ σg + g0 ∘ₗ LinearMap.snd R P1 Q0 ∘ₗ σf ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ σg)

lemma cJ1_inl : cJ1 P1 Q0 S0 ∘ₗ LinearMap.inl R P1 Q0 = cE1 (R := R) P1 Q0 S0 := by
  ext <;> simp [cJ1, cE1]
lemma cJ1_inr : cJ1 P1 Q0 S0 ∘ₗ LinearMap.inr R P1 Q0 = cEQ (R := R) P1 Q0 S0 := by
  ext <;> simp [cJ1, cEQ]
lemma cI13_inl : cI13 P1 Q0 S0 ∘ₗ LinearMap.inl R P1 S0 = cE1 (R := R) P1 Q0 S0 := by
  ext <;> simp [cI13, cE1]
lemma cI13_inr : cI13 P1 Q0 S0 ∘ₗ LinearMap.inr R P1 S0 = cES (R := R) P1 Q0 S0 := by
  ext <;> simp [cI13, cES]
lemma cJ2_inl (σf : Q1 →ₗ[R] P1 × Q0) :
    cJ2 (S0 := S0) σf ∘ₗ LinearMap.inl R Q1 S0 = cJ1 P1 Q0 S0 ∘ₗ σf := by
  ext <;> simp [cJ2, cES]
lemma cJ2_inr (σf : Q1 →ₗ[R] P1 × Q0) :
    cJ2 (S0 := S0) σf ∘ₗ LinearMap.inr R Q1 S0 = cES P1 Q0 S0 := by
  ext <;> simp [cJ2, cES, cJ1]

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S0] [Module.Projective R S0] [Module.Finite R S1] [Module.Projective R S1]
  {p0 p1 q0 q1 s0 s1 : ℕ}

lemma cSgf_spec (hf : IsQIso d d' f0 f1) (hg : IsQIso d' d'' g0 g1) :
    coneOut d'' (g1 ∘ₗ f1) ∘ₗ cSgf hf.sec hg.sec g0 = LinearMap.id := by
  ext e
  have e1 := LinearMap.congr_fun hg.sec_spec e
  have e2 := LinearMap.congr_fun hf.sec_spec (hg.sec e).1
  simp only [LinearMap.comp_apply, coneOut_apply, LinearMap.id_apply] at e1 e2
  simp only [cSgf, LinearMap.comp_apply, coneOut_apply, LinearMap.id_apply, LinearMap.prod_apply,
    Pi.prod, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add,
    ← hg.comm]
  conv_rhs => rw [← e1]
  conv_rhs => rw [← e2]
  simp only [map_sub]
  abel

lemma cocA (hf : IsQIso d d' f0 f1) (q : Q0) :
    ∃ t, (cJ2 (S0 := S0) hf.sec ∘ₗ coneIn d' g0) q =
      cK P1 g0 q + (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) t := by
  have h0 : coneOut d' f1 (hf.sec (d' q) + (0, q)) = 0 := by
    have := LinearMap.congr_fun hf.sec_spec (d' q)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [map_add, this]; simp
  obtain ⟨t, ht⟩ := (hf.exact _).mp h0
  refine ⟨t, ?_⟩
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  simp only [coneIn_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
  ext <;> simp [cJ2, cK, cJ1, cES, cEQ, h1, h2]

lemma cocB (σf : Q1 →ₗ[R] P1 × Q0) (σg : S1 →ₗ[R] Q1 × S0) (v : S1) :
    ∃ t, (cJ2 (S0 := S0) σf ∘ₗ σg) v = (cI13 P1 Q0 S0 ∘ₗ cSgf σf σg g0) v + cK P1 g0 t := by
  refine ⟨-(σf (σg v).1).2, ?_⟩
  ext <;> simp [cJ2, cK, cJ1, cES, cEQ, cI13, cSgf]

lemma cocC (x : P0) :
    ∃ t, (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) x =
      (cI13 P1 Q0 S0 ∘ₗ coneIn d (g0 ∘ₗ f0)) x + cK P1 g0 t := by
  refine ⟨-(f0 x), ?_⟩
  ext <;> simp [cK, cJ1, cES, cEQ, cI13]

lemma cocE (q : Q0) :
    ∃ t, cK P1 g0 q = (-cEQ (R := R) P1 Q0 S0) q + cI13 (R := R) P1 Q0 S0 t :=
  ⟨((0 : P1), g0 q), by ext <;> simp [cK, cES, cEQ, cI13]⟩

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q1] [Module.Projective R Q1] [Module.Finite R S1] [Module.Projective R S1] in
lemma hasRank_QS (hQ0 : HasRank (R := R) Q0 q0) (hS0 : HasRank (R := R) S0 s0) :
    HasRank (R := R) (Q0 × S0) (q0 + s0) := fun p => by
  rw [rankAtStalk_prod, Pi.add_apply, hQ0 p, hS0 p]

/-- The injective map `det P¹ ⊗ (det Q⁰ ⊗ det S⁰) → ⋀ V`, `γ ⊗ δ ⊗ η ↦ γ ∧ δ ∧ η`. -/
def cocT (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hS0 : HasRank (R := R) S0 s0) :
    det (R := R) P1 p1 ⊗[R] (det (R := R) Q0 q0 ⊗[R] det (R := R) S0 s0) →ₗ[R]
      ExteriorAlgebra R (P1 × (Q0 × S0)) :=
  (⋀[R]^(p1 + (q0 + s0)) (P1 × (Q0 × S0))).subtype ∘ₗ
    (μsplit hP1 (hasRank_QS hQ0 hS0)).toLinearMap ∘ₗ
    LinearMap.lTensor _ (μsplit hQ0 hS0).toLinearMap

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S1] [Module.Projective R S1] in
lemma cocT_injective (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hS0 : HasRank (R := R) S0 s0) : Function.Injective (cocT hP1 hQ0 hS0) :=
  Subtype.val_injective.comp ((μsplit hP1 (hasRank_QS hQ0 hS0)).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ (μsplit hQ0 hS0).injective))

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S1] [Module.Projective R S1] in
lemma cocT_tmul (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hS0 : HasRank (R := R) S0 s0) (γ : ⋀[R]^p1 P1) (δ : ⋀[R]^q0 Q0) (η : ⋀[R]^s0 S0) :
    cocT hP1 hQ0 hS0 (γ ⊗ₜ (δ ⊗ₜ η)) =
      ((map p1 (cE1 P1 Q0 S0) γ : ⋀[R]^p1 (P1 × (Q0 × S0))) : ExteriorAlgebra R (P1 × (Q0 × S0))) *
        ((map q0 (cEQ P1 Q0 S0) δ : ⋀[R]^q0 (P1 × (Q0 × S0))) :
          ExteriorAlgebra R (P1 × (Q0 × S0))) *
        ((map s0 (cES P1 Q0 S0) η : ⋀[R]^s0 (P1 × (Q0 × S0))) :
          ExteriorAlgebra R (P1 × (Q0 × S0))) := by
  simp only [cocT, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    Submodule.subtype_apply]
  rw [μsplit_coe, coe_map (q0 + s0) (LinearMap.inr R P1 (Q0 × S0)), μsplit_coe, map_mul,
    ← coe_map_comp, ← coe_map_comp, mul_assoc]
  rfl

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S1] [Module.Projective R S1] in
lemma cocWay1a (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hS0 : HasRank (R := R) S0 s0) (w : det (R := R) P1 p1 ⊗[R] det (R := R) Q0 q0)
    (η : ⋀[R]^s0 S0) :
    cocT hP1 hQ0 hS0 (TensorProduct.assoc R _ _ _ (w ⊗ₜ η)) =
      ExteriorAlgebra.map (cJ1 P1 Q0 S0) ((μsplit hP1 hQ0 w : ⋀[R]^(p1 + q0) (P1 × Q0)) :
          ExteriorAlgebra R (P1 × Q0)) *
        ((map s0 (cES P1 Q0 S0) η : ⋀[R]^s0 (P1 × (Q0 × S0))) :
          ExteriorAlgebra R (P1 × (Q0 × S0))) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [zero_tmul, LinearEquiv.map_zero, LinearMap.map_zero, LinearEquiv.map_zero,
      ZeroMemClass.coe_zero, map_zero, zero_mul]
  | tmul γ δ =>
    rw [TensorProduct.assoc_tmul, cocT_tmul, μsplit_coe, map_mul, ← coe_map_comp, ← coe_map_comp,
      cJ1_inl, cJ1_inr]
  | add w w' hw hw' => rw [add_tmul, LinearEquiv.map_add, LinearMap.map_add, hw, hw',
      LinearEquiv.map_add, Submodule.coe_add, map_add, add_mul]

set_option maxHeartbeats 2000000 in
lemma cocWay1 [Nontrivial R] (hf : IsQIso d d' f0 f1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (hS0 : HasRank (R := R) S0 s0) (α : ⋀[R]^p0 P0)
    (z : det (R := R) Q1 q1 ⊗[R] det (R := R) S0 s0) :
    cocT hP1 hQ0 hS0 (cocF1 (conePhi hf hP0 hP1 hQ0 hQ1) (α ⊗ₜ z)) = (-1 : R) ^ (p0 * q1) •
      (((map p0 (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) α : ⋀[R]^p0 (P1 × (Q0 × S0))) :
          ExteriorAlgebra R (P1 × (Q0 × S0))) *
        ExteriorAlgebra.map (cJ2 hf.sec) ((μsplit hQ1 hS0 z : ⋀[R]^(q1 + s0) (Q1 × S0)) :
          ExteriorAlgebra R (Q1 × S0))) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [tmul_zero, LinearMap.map_zero, LinearMap.map_zero, LinearEquiv.map_zero,
      ZeroMemClass.coe_zero, map_zero, mul_zero, smul_zero]
  | tmul β η =>
    rw [cocF1_tmul, cocWay1a, conePhi_spec hf hP0 hP1 hQ0 hQ1 hf.sec hf.sec_spec, map_mul,
      ← coe_map_comp, ← coe_map_comp, μsplit_coe, map_mul, ← coe_map_comp, ← coe_map_comp,
      cJ2_inl, cJ2_inr, ← mul_assoc, mul_comm_graded (map p0 (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) α),
      smul_mul_assoc, smul_smul, neg_one_pow_mul_self, one_smul]
  | add z z' hz hz' =>
    have e1 : cocT hP1 hQ0 hS0 (cocF1 (conePhi hf hP0 hP1 hQ0 hQ1) (α ⊗ₜ (z + z'))) =
        cocT hP1 hQ0 hS0 (cocF1 (conePhi hf hP0 hP1 hQ0 hQ1) (α ⊗ₜ z)) +
          cocT hP1 hQ0 hS0 (cocF1 (conePhi hf hP0 hP1 hQ0 hQ1) (α ⊗ₜ z')) := by
      rw [tmul_add, LinearMap.map_add, LinearMap.map_add]
    have e2 : ((μsplit hQ1 hS0 (z + z') : ⋀[R]^(q1 + s0) (Q1 × S0)) : ExteriorAlgebra R (Q1 × S0)) =
        (μsplit hQ1 hS0 z : ⋀[R]^(q1 + s0) (Q1 × S0)) + (μsplit hQ1 hS0 z' : ⋀[R]^(q1 + s0) (Q1 × S0)) := by
      rw [LinearEquiv.map_add, Submodule.coe_add]
    rw [e1, e2, hz, hz', map_add, mul_add, smul_add]

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S1] [Module.Projective R S1] in
lemma cocWay2a (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hS0 : HasRank (R := R) S0 s0) (w : det (R := R) P1 p1 ⊗[R] det (R := R) S0 s0)
    (δ : ⋀[R]^q0 Q0) :
    cocT hP1 hQ0 hS0 (cocF2 (w ⊗ₜ δ)) = (-1 : R) ^ (s0 * q0) •
      (ExteriorAlgebra.map (cI13 P1 Q0 S0) ((μsplit hP1 hS0 w : ⋀[R]^(p1 + s0) (P1 × S0)) :
          ExteriorAlgebra R (P1 × S0)) *
        ((map q0 (cEQ P1 Q0 S0) δ : ⋀[R]^q0 (P1 × (Q0 × S0))) :
          ExteriorAlgebra R (P1 × (Q0 × S0)))) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [zero_tmul, LinearMap.map_zero, LinearMap.map_zero, LinearEquiv.map_zero,
      ZeroMemClass.coe_zero, map_zero, zero_mul, smul_zero]
  | tmul γ η =>
    rw [cocF2_tmul, cocT_tmul, μsplit_coe, map_mul, ← coe_map_comp, ← coe_map_comp,
      cI13_inl, cI13_inr, mul_assoc, mul_assoc,
      mul_comm_graded (map s0 (cES P1 Q0 S0) η) (map q0 (cEQ P1 Q0 S0) δ), mul_smul_comm,
      smul_smul, neg_one_pow_mul_self, one_smul]
  | add w w' hw hw' => rw [add_tmul, (cocF2 (R := R)).map_add, (cocT hP1 hQ0 hS0).map_add, hw, hw',
      (μsplit hP1 hS0).map_add, Submodule.coe_add, map_add, add_mul, smul_add]

set_option maxHeartbeats 2000000 in
/-- **The cocycle identity for cone isomorphisms**, with sign
`(-1)^{p₀q₁ + p₀s₁ + q₀ + s₀q₀}`. -/
theorem conePhi_cocycle [Nontrivial R] (hf : IsQIso d d' f0 f1) (hg : IsQIso d' d'' g0 g1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (hS0 : HasRank (R := R) S0 s0) (hS1 : HasRank (R := R) S1 s1)
    (ε : ⋀[R]^s1 S1) (α : ⋀[R]^p0 P0) (δ : ⋀[R]^q0 Q0) :
    cocF1 (conePhi hf hP0 hP1 hQ0 hQ1) (α ⊗ₜ conePhi hg hQ0 hQ1 hS0 hS1 (ε ⊗ₜ δ)) =
      ((-1 : R) ^ (p0 * q1 + p0 * s1 + q0 + s0 * q0)) •
        cocF2 (conePhi (hf.comp hg) hP0 hP1 hS0 hS1 (ε ⊗ₜ α) ⊗ₜ δ) := by
  apply cocT_injective hP1 hQ0 hS0
  have hPS : HasRank (R := R) (P1 × S0) (p1 + s0) := fun p => by
    rw [rankAtStalk_prod, Pi.add_apply, hP1 p, hS0 p]
  -- Way 1
  rw [cocWay1 hf hP0 hP1 hQ0 hQ1 hS0, conePhi_spec hg hQ0 hQ1 hS0 hS1 hg.sec hg.sec_spec, map_mul,
    ← coe_map_comp, ← coe_map_comp, ← mul_assoc]
  -- steps A, B, C
  rw [wedge_map_indep_mid hP0 (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) (cK P1 g0)
      (cJ2 hf.sec ∘ₗ coneIn d' g0) (cocA hf) α _ δ]
  rw [mul_assoc, wedge_map_indep_right hQ0 (cK P1 g0) (cI13 P1 Q0 S0 ∘ₗ cSgf hf.sec hg.sec g0)
      (cJ2 hf.sec ∘ₗ hg.sec) (cocB hf.sec hg.sec) ε δ, ← mul_assoc]
  rw [wedge_map_indep_right_mid hQ0 (cK P1 g0) (cI13 P1 Q0 S0 ∘ₗ coneIn d (g0 ∘ₗ f0))
      (cJ1 P1 Q0 S0 ∘ₗ coneIn d f0) cocC α _ δ]
  -- step D
  rw [mul_comm_graded (map p0 (cI13 P1 Q0 S0 ∘ₗ coneIn d (g0 ∘ₗ f0)) α), smul_mul_assoc]
  -- step E
  have hZ : ((map s1 (cI13 P1 Q0 S0 ∘ₗ cSgf hf.sec hg.sec g0) ε : ⋀[R]^s1 (P1 × (Q0 × S0))) :
        ExteriorAlgebra R (P1 × (Q0 × S0))) *
      ((map p0 (cI13 P1 Q0 S0 ∘ₗ coneIn d (g0 ∘ₗ f0)) α : ⋀[R]^p0 (P1 × (Q0 × S0))) :
        ExteriorAlgebra R (P1 × (Q0 × S0))) =
      ((map (p1 + s0) (cI13 P1 Q0 S0) (μsplit hP1 hS0
        (conePhi (hf.comp hg) hP0 hP1 hS0 hS1 (ε ⊗ₜ α))) : ⋀[R]^(p1 + s0) (P1 × (Q0 × S0))) :
        ExteriorAlgebra R (P1 × (Q0 × S0))) := by
    rw [coe_map (p1 + s0) (cI13 P1 Q0 S0), conePhi_spec (hf.comp hg) hP0 hP1 hS0 hS1 _ (cSgf_spec hf hg), map_mul,
      ← coe_map_comp, ← coe_map_comp]
  have hE := congrArg Subtype.val (wedge_map_indep (cI13 P1 Q0 S0) hPS (-cEQ P1 Q0 S0)
    (cK P1 g0) cocE (μsplit hP1 hS0 (conePhi (hf.comp hg) hP0 hP1 hS0 hS1 (ε ⊗ₜ α))) δ)
  rw [wedge_coe, wedge_coe, map_neg_pow, Submodule.coe_smul, mul_smul_comm] at hE
  rw [hZ, hE]
  -- Way 2
  rw [LinearMap.map_smul, cocWay2a hP1 hQ0 hS0, coe_map (p1 + s0) (cI13 P1 Q0 S0)]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [pow_add, pow_add, pow_add]
  linear_combination (exp := 1) ((-1 : R) ^ (p0 * q1) * (-1) ^ (p0 * s1) * (-1) ^ q0) *
    (neg_one_pow_mul_self (R := R) (s0 * q0)).symm

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S0] [Module.Projective R S0] [Module.Finite R S1] [Module.Projective R S1] in
lemma neg_one_pow_detQ_sign {p0 q0 q1 s0 s1 : ℕ} (h : q0 + s1 = q1 + s0) :
    (-1 : R) ^ (s0 * (q0 + 1)) * (-1) ^ (q0 * (p0 + 1)) *
        (-1) ^ (p0 * q1 + p0 * s1 + q0 + s0 * q0) = (-1) ^ (s0 * (p0 + 1)) := by
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_congr
  have h' : ((q0 + s1 : ℕ) : ZMod 2) = ((q1 + s0 : ℕ) : ZMod 2) := by rw [h]
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast at h' ⊢
  linear_combination (p0 : ZMod 2) * h' + ((s0 : ZMod 2) * q0 + q0 + p0 * q1) * h2

end Comp

/-! ### The functorial determinant of a quasi-isomorphism -/

section DetQ

variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1]
  [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R S0] [Module.Projective R S0] [Module.Finite R S1] [Module.Projective R S1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {d'' : S0 →ₗ[R] S1}
  {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1} {g0 : Q0 →ₗ[R] S0} {g1 : Q1 →ₗ[R] S1}
  {p0 p1 q0 q1 s0 s1 : ℕ} [Nontrivial R]

/-- **The determinant of a quasi-isomorphism**, `detCx P ≃ detCx Q`: `pushQ` with the sign
`(-1)^{q₀(p₀+1)}`, which makes it strictly functorial. -/
def detQ (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R] detCx (R := R) Q0 Q1 q0 q1 :=
  pushQ hq hP0 hP1 hQ0 hQ1 ≪≫ₗ LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (q0 * (p0 + 1)))

lemma detQ_apply (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ hq hP0 hP1 hQ0 hQ1 φ = (-1 : R) ^ (q0 * (p0 + 1)) • pushQ hq hP0 hP1 hQ0 hQ1 φ := by
  simp only [detQ, LinearEquiv.trans_apply]
  change (((-1 : Rˣ) ^ (q0 * (p0 + 1))) • (pushQ hq hP0 hP1 hQ0 hQ1 φ) :
    detCx (R := R) Q0 Q1 q0 q1) = _
  rw [Units.smul_def]
  simp

/-- **Functoriality**: `detQ (g ∘ f) = detQ g ∘ detQ f`. -/
theorem detQ_comp (hf : IsQIso d d' f0 f1) (hg : IsQIso d' d'' g0 g1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (hS0 : HasRank (R := R) S0 s0) (hS1 : HasRank (R := R) S1 s1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ (hf.comp hg) hP0 hP1 hS0 hS1 φ =
      detQ hg hQ0 hQ1 hS0 hS1 (detQ hf hP0 hP1 hQ0 hQ1 φ) := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ1)
  have key := comp_of_cocycle (conePhi hf hP0 hP1 hQ0 hQ1) (conePhi hg hQ0 hQ1 hS0 hS1)
    (conePhi (hf.comp hg) hP0 hP1 hS0 hS1) _
    (fun c a b => conePhi_cocycle hf hg hP0 hP1 hQ0 hQ1 hS0 hS1 c a b) φ
    (pushQ hf hP0 hP1 hQ0 hQ1 φ) (pushQ hg hQ0 hQ1 hS0 hS1 (pushQ hf hP0 hP1 hQ0 hQ1 φ))
    (pushQ (hf.comp hg) hP0 hP1 hS0 hS1 φ)
    (pushQ_spec hf hP0 hP1 hQ0 hQ1 φ) (pushQ_spec hg hQ0 hQ1 hS0 hS1 _)
    (pushQ_spec (hf.comp hg) hP0 hP1 hS0 hS1 φ)
  rw [detQ_apply, detQ_apply, detQ_apply, LinearEquiv.map_smul, key, smul_smul, smul_smul,
    neg_one_pow_detQ_sign (hg.euler hQ0 hQ1 hS0 hS1)]

/-- **The identity**: `detQ id = id`. -/
theorem detQ_id (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (φ : detCx (R := R) P0 P1 p0 p1) : detQ (isQIso_id d) hP0 hP1 hP0 hP1 φ = φ := by
  rw [detQ_apply, pushQ_id, (Nat.even_mul_succ_self p0).neg_one_pow, one_smul]

/-- **Homotopy invariance** of `detQ`. -/
theorem detQ_homotopy {g0 : P0 →ₗ[R] Q0} {g1 : P1 →ₗ[R] Q1}
    (hf : IsQIso d d' f0 f1) (hg : IsQIso d d' g0 g1) (h : P1 →ₗ[R] Q0)
    (h0 : f0 = g0 + h ∘ₗ d) (h1 : f1 = g1 + d' ∘ₗ h)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ hf hP0 hP1 hQ0 hQ1 φ = detQ hg hP0 hP1 hQ0 hQ1 φ := by
  rw [detQ_apply, detQ_apply, pushQ_homotopy hf hg h h0 h1]

/-- For an **isomorphism of complexes**, `detQ φ = ⋀f₀ ∘ φ ∘ (⋀f₁)⁻¹`. -/
theorem detQ_iso (e0 : P0 ≃ₗ[R] Q0) (e1 : P1 ≃ₗ[R] Q1)
    (hc : e1.toLinearMap ∘ₗ d = d' ∘ₗ e0.toLinearMap)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 p0)
    (hQ1 : HasRank (R := R) Q1 p1) (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ (isQIso_of_iso e0 e1 hc) hP0 hP1 hQ0 hQ1 φ =
      exteriorPower.map p0 e0.toLinearMap ∘ₗ φ ∘ₗ exteriorPower.map p1 e1.symm.toLinearMap := by
  rw [detQ_apply, pushQ_iso e0 e1 hc hP0 hP1 hQ0 hQ1, (Nat.even_mul_succ_self p0).neg_one_pow, one_smul]

end DetQ

end ArithCoh.Deligne
