import RequestProject.Deligne.VecBundleSESNat

/-!
# Naturality of `detSES` along quasi-isomorphisms of short exact sequences (§9 inputs, B3b)

**`pushQ_detSES`**: for a map `f : (P' → P → P'') → (Q' → Q → Q'')` of termwise short exact
sequences of perfect two-term complexes which is a quasi-isomorphism on all three terms,
`pushQ f (detSES_P (φ' ⊗ φ'')) = (-1)^{q''₁ p'₀ + q'₀ p''₁} · detSES_Q (pushQ f' φ' ⊗ pushQ f'' φ'')`.
From `pushQ_unique` and `detSES_nat_key` on product elements (`pushQ_detSES_elt`).

General: any nontrivial commutative ring, all ranks.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

lemma smul_neg_one_pow_eq {A : Type*} [AddCommGroup A] [Module R A] {x y : A} (n : ℕ)
    (h : x = (-1 : R) ^ n • y) : (-1 : R) ^ n • x = y := by
  rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

section Nat

variable {P'0 P'1 P0 P1 P''0 P''1 Q'0 Q'1 Q0 Q1 Q''0 Q''1 : Type*}
  [AddCommGroup P'0] [Module R P'0] [AddCommGroup P'1] [Module R P'1]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P''0] [Module R P''0] [AddCommGroup P''1] [Module R P''1]
  [AddCommGroup Q'0] [Module R Q'0] [AddCommGroup Q'1] [Module R Q'1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup Q''0] [Module R Q''0] [AddCommGroup Q''1] [Module R Q''1]
  {dP' : P'0 →ₗ[R] P'1} {dP : P0 →ₗ[R] P1} {dP'' : P''0 →ₗ[R] P''1}
  {dQ' : Q'0 →ₗ[R] Q'1} {dQ : Q0 →ₗ[R] Q1} {dQ'' : Q''0 →ₗ[R] Q''1}
  {f'0 : P'0 →ₗ[R] Q'0} {f'1 : P'1 →ₗ[R] Q'1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}
  {f''0 : P''0 →ₗ[R] Q''0} {f''1 : P''1 →ₗ[R] Q''1}

variable [Module.Finite R P'0] [Module.Projective R P'0] [Module.Finite R P'1]
  [Module.Projective R P'1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] [Module.Finite R P''0] [Module.Projective R P''0] [Module.Finite R P''1]
  [Module.Projective R P''1] [Module.Finite R Q'0] [Module.Projective R Q'0] [Module.Finite R Q'1]
  [Module.Projective R Q'1] [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1]
  [Module.Projective R Q1] [Module.Finite R Q''0] [Module.Projective R Q''0] [Module.Finite R Q''1]
  [Module.Projective R Q''1]
  {p'0 p'1 p''0 p''1 q'0 q'1 q''0 q''1 : ℕ} [Nontrivial R]

/-- The characterization of `pushQ_detSES` on product elements. -/
theorem pushQ_detSES_elt (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (hf' : IsQIso dP' dQ' f'0 f'1) (hf : IsQIso dP dQ f0 f1) (hf'' : IsQIso dP'' dQ'' f''0 f''1)
    (c0 : f0 ∘ₗ SP.i0 = SQ.i0 ∘ₗ f'0) (c1 : f1 ∘ₗ SP.i1 = SQ.i1 ∘ₗ f'1)
    (c0' : SQ.π0 ∘ₗ f0 = f''0 ∘ₗ SP.π0) (c1' : SQ.π1 ∘ₗ f1 = f''1 ∘ₗ SP.π1)
    (hp'0 : HasRank (R := R) P'0 p'0) (hp'1 : HasRank (R := R) P'1 p'1)
    (hp''0 : HasRank (R := R) P''0 p''0) (hp''1 : HasRank (R := R) P''1 p''1)
    (hq'0 : HasRank (R := R) Q'0 q'0) (hq'1 : HasRank (R := R) Q'1 q'1)
    (hq''0 : HasRank (R := R) Q''0 q''0) (hq''1 : HasRank (R := R) Q''1 q''1)
    (hP0 : HasRank (R := R) P0 (p'0 + p''0)) (hP1 : HasRank (R := R) P1 (p'1 + p''1))
    (hQ0 : HasRank (R := R) Q0 (q'0 + q''0)) (hQ1 : HasRank (R := R) Q1 (q'1 + q''1))
    (φ' : detCx (R := R) P'0 P'1 p'0 p'1) (φ'' : detCx (R := R) P''0 P''1 p''0 p''1)
    (γ' : ⋀[R]^p'1 P'1) (γ'' : ⋀[R]^p''1 P''1) (β' : ⋀[R]^q'1 Q'1) (β'' : ⋀[R]^q''1 Q''1) :
    detMulEquiv SP.h1 hp'1 hp''1 (γ' ⊗ₜ γ'') ⊗ₜ
        ((-1 : R) ^ (q''1 * p'0 + q'0 * p''1) •
          detSES SQ.h0 SQ.h1 hq'0 hq''0 hq'1 hq''1
            (pushQ hf' hp'0 hp'1 hq'0 hq'1 φ' ⊗ₜ pushQ hf'' hp''0 hp''1 hq''0 hq''1 φ''))
          (detMulEquiv SQ.h1 hq'1 hq''1 (β' ⊗ₜ β'')) =
      conePhi hf hP0 hP1 hQ0 hQ1 (detMulEquiv SQ.h1 hq'1 hq''1 (β' ⊗ₜ β'') ⊗ₜ
        detSES SP.h0 SP.h1 hp'0 hp''0 hp'1 hp''1 (φ' ⊗ₜ φ'')
          (detMulEquiv SP.h1 hp'1 hp''1 (γ' ⊗ₜ γ''))) := by
  obtain ⟨σ', hσ'⟩ := Module.projective_lifting_property (coneOut dQ' f'1) LinearMap.id hf'.surj
  obtain ⟨σ'', hσ''⟩ :=
    Module.projective_lifting_property (coneOut dQ'' f''1) LinearMap.id hf''.surj
  obtain ⟨σ, hσ, key⟩ := detSES_nat_key SP SQ hf' c0 c1 c0' c1' hp'0 hp'1 hp''0 hp''1 hq'0
    hq'1 hq''0 hq''1 σ' hσ' σ'' hσ''
  apply (μsplit hP1 hQ0).injective
  apply Subtype.ext
  rw [LinearMap.smul_apply, detSES_tmul, detSES_tmul, tmul_smul, LinearEquiv.map_smul,
    Submodule.coe_smul, μsplit_coe, conePhi_spec hf hP0 hP1 hQ0 hQ1 σ hσ, coe_map, coe_map,
    coe_map, coe_map]
  exact smul_neg_one_pow_eq _ (key γ' γ'' β' β'' (φ' γ') (φ'' γ'')
    (pushQ hf' hp'0 hp'1 hq'0 hq'1 φ' β') (pushQ hf'' hp''0 hp''1 hq''0 hq''1 φ'' β'')
    (pushQ_ea hf' hp'0 hp'1 hq'0 hq'1 σ' hσ' φ' γ' β')
    (pushQ_ea hf'' hp''0 hp''1 hq''0 hq''1 σ'' hσ'' φ'' γ'' β''))

/-- **Naturality of `detSES`** along a map of short exact sequences of perfect two-term
complexes that is a quasi-isomorphism on all three terms, for the raw `pushQ`: it holds up to the
Koszul sign `(-1)^{q''₁ p'₀ + q'₀ p''₁}`. -/
theorem pushQ_detSES (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (hf' : IsQIso dP' dQ' f'0 f'1) (hf : IsQIso dP dQ f0 f1) (hf'' : IsQIso dP'' dQ'' f''0 f''1)
    (c0 : f0 ∘ₗ SP.i0 = SQ.i0 ∘ₗ f'0) (c1 : f1 ∘ₗ SP.i1 = SQ.i1 ∘ₗ f'1)
    (c0' : SQ.π0 ∘ₗ f0 = f''0 ∘ₗ SP.π0) (c1' : SQ.π1 ∘ₗ f1 = f''1 ∘ₗ SP.π1)
    (hp'0 : HasRank (R := R) P'0 p'0) (hp'1 : HasRank (R := R) P'1 p'1)
    (hp''0 : HasRank (R := R) P''0 p''0) (hp''1 : HasRank (R := R) P''1 p''1)
    (hq'0 : HasRank (R := R) Q'0 q'0) (hq'1 : HasRank (R := R) Q'1 q'1)
    (hq''0 : HasRank (R := R) Q''0 q''0) (hq''1 : HasRank (R := R) Q''1 q''1)
    (hP0 : HasRank (R := R) P0 (p'0 + p''0)) (hP1 : HasRank (R := R) P1 (p'1 + p''1))
    (hQ0 : HasRank (R := R) Q0 (q'0 + q''0)) (hQ1 : HasRank (R := R) Q1 (q'1 + q''1))
    (φ' : detCx (R := R) P'0 P'1 p'0 p'1) (φ'' : detCx (R := R) P''0 P''1 p''0 p''1) :
    pushQ hf hP0 hP1 hQ0 hQ1 (detSES SP.h0 SP.h1 hp'0 hp''0 hp'1 hp''1 (φ' ⊗ₜ φ'')) =
      (-1 : R) ^ (q''1 * p'0 + q'0 * p''1) •
        detSES SQ.h0 SQ.h1 hq'0 hq''0 hq'1 hq''1
          (pushQ hf' hp'0 hp'1 hq'0 hq'1 φ' ⊗ₜ pushQ hf'' hp''0 hp''1 hq''0 hq''1 φ'') := by
  apply pushQ_unique
  intro γ β
  obtain ⟨t, rfl⟩ := (detMulEquiv SP.h1 hp'1 hp''1).surjective γ
  obtain ⟨u, rfl⟩ := (detMulEquiv SQ.h1 hq'1 hq''1).surjective β
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, zero_tmul, LinearMap.map_zero, tmul_zero,
      LinearEquiv.map_zero]
  | add t t' ht ht' => rw [LinearEquiv.map_add, add_tmul, ht, ht', LinearMap.map_add, tmul_add,
      LinearEquiv.map_add]
  | tmul γ' γ'' =>
    induction u using TensorProduct.induction_on with
    | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero, tmul_zero, zero_tmul,
        LinearEquiv.map_zero]
    | add u u' hu hu' => rw [LinearEquiv.map_add, LinearMap.map_add, tmul_add, hu, hu', add_tmul,
        LinearEquiv.map_add]
    | tmul β' β'' =>
      exact pushQ_detSES_elt SP SQ hf' hf hf'' c0 c1 c0' c1' hp'0 hp'1 hp''0 hp''1 hq'0 hq'1 hq''0
        hq''1 hP0 hP1 hQ0 hQ1 φ' φ'' γ' γ'' β' β''

end Nat

end ArithCoh.Deligne
