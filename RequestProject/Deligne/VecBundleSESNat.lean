import RequestProject.Deligne.VecBundleSESAux

/-!
# Naturality of `detSES`: the exterior-algebra identity (§9 inputs, B3b)

The main result `pushQ_detSES` is in `VecBundleSESPush`; this file proves its core,
`detSES_nat_key`. The statement:

For a map `f : (P' → P → P'') → (Q' → Q → Q'')` of termwise short exact sequences of perfect
two-term complexes which is a quasi-isomorphism on all three terms,

  `pushQ f (detSES_P (φ' ⊗ φ'')) = (-1)^{q''₁ p'₀ + q'₀ p''₁} · detSES_Q (pushQ f' φ' ⊗ pushQ f'' φ'')`

(**`pushQ_detSES`**). The sign is the Koszul sign of the two interchanges
`det Q''¹ ↔ det P'⁰` (cone side) and `det P''¹ ↔ det Q'⁰` (split side). `VecBundleSESSign`
converts it into strict naturality of a sign-corrected `detSES` for D1c's normalized `detQ`.

Proof: `pushQ_unique`, with the elements of `det P¹`, `det Q¹` written as products through the
two sequences, everything evaluated in `⋀(P¹ × Q⁰)` with an adapted section of the cone map
(`exists_adapted_section`), and the `''`-factors moved into place by the vanishing argument
(`eaMap_absorb`) against the top-degree `'`-factor.

General: any nontrivial commutative ring, all ranks.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

lemma ea_map_map {M N W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W] (f : N →ₗ[R] W) (g : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map f (ExteriorAlgebra.map g x) = ExteriorAlgebra.map (f ∘ₗ g) x := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

lemma ea_mul_comm {M : Type*} [AddCommGroup M] [Module R M] {p q : ℕ} {N P : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : N →ₗ[R] M) (g : P →ₗ[R] M)
    (x : ⋀[R]^p N) (y : ⋀[R]^q P) :
    ExteriorAlgebra.map f (x : ExteriorAlgebra R N) * ExteriorAlgebra.map g (y : ExteriorAlgebra R P) =
      (-1 : R) ^ (p * q) •
        (ExteriorAlgebra.map g (y : ExteriorAlgebra R P) * ExteriorAlgebra.map f (x : ExteriorAlgebra R N)) := by
  rw [← coe_map, ← coe_map, mul_comm_graded]

lemma swap_mid {A : Type*} [Ring A] [Algebra R A] (a b c d : A) (s : R)
    (h : b * c = s • (c * b)) : a * b * (c * d) = s • (a * c * (b * d)) := by
  calc a * b * (c * d) = a * (b * c) * d := by simp only [mul_assoc]
    _ = a * (s • (c * b)) * d := by rw [h]
    _ = s • (a * c * (b * d)) := by rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]

lemma neg_one_pow_shift (a b : ℕ) : (-1 : R) ^ b = (-1) ^ (a + b) * (-1) ^ a := by
  rw [pow_add, mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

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

/-- `coneIn` is compatible with the inclusions. -/
lemma coneIn_comp_i0 (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (c0 : f0 ∘ₗ SP.i0 = SQ.i0 ∘ₗ f'0) :
    coneIn dP f0 ∘ₗ SP.i0 = SP.i1.prodMap SQ.i0 ∘ₗ coneIn dP' f'0 := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · exact LinearMap.congr_fun SP.ci x
  · exact LinearMap.congr_fun c0 x

/-- `coneIn` is compatible with sections of the projections, up to the image of `P'¹ × Q'⁰`. -/
lemma coneIn_sec (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (c0' : SQ.π0 ∘ₗ f0 = f''0 ∘ₗ SP.π0) (sP0 : P''0 →ₗ[R] P0) (hsP0 : SP.π0 ∘ₗ sP0 = LinearMap.id)
    (sP1 : P''1 →ₗ[R] P1) (hsP1 : SP.π1 ∘ₗ sP1 = LinearMap.id)
    (sQ0 : Q''0 →ₗ[R] Q0) (hsQ0 : SQ.π0 ∘ₗ sQ0 = LinearMap.id) (x : P''0) :
    ∃ t, coneIn dP f0 (sP0 x) = sP1.prodMap sQ0 (coneIn dP'' f''0 x) + SP.i1.prodMap SQ.i0 t := by
  have e0 := LinearMap.congr_fun hsP0 x
  have e1 := LinearMap.congr_fun hsP1 (dP'' x)
  have e2 := LinearMap.congr_fun hsQ0 (f''0 x)
  have e3 := LinearMap.congr_fun SP.cπ (sP0 x)
  have e4 := LinearMap.congr_fun c0' (sP0 x)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at e0 e1 e2 e3 e4
  obtain ⟨t, ht⟩ := ((SP.h1.prodMap SQ.h0).exact
    (coneIn dP f0 (sP0 x) - sP1.prodMap sQ0 (coneIn dP'' f''0 x))).mp (by
      refine Prod.ext ?_ ?_
      · simp [← e3, e0, e1]
      · simp [e4, e0, e2])
  exact ⟨t, by rw [ht, add_sub_cancel]⟩

variable [Module.Finite R P'0] [Module.Projective R P'0] [Module.Finite R P'1]
  [Module.Projective R P'1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] [Module.Finite R P''0] [Module.Projective R P''0] [Module.Finite R P''1]
  [Module.Projective R P''1] [Module.Finite R Q'0] [Module.Projective R Q'0] [Module.Finite R Q'1]
  [Module.Projective R Q'1] [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1]
  [Module.Projective R Q1] [Module.Finite R Q''0] [Module.Projective R Q''0] [Module.Finite R Q''1]
  [Module.Projective R Q''1]
  {p'0 p'1 p''0 p''1 q'0 q'1 q''0 q''1 : ℕ} [Nontrivial R]

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1] in
/-- **The exterior-algebra identity behind `pushQ_detSES`.** With an adapted section `σ` of the
middle cone map, the two products through the sequences agree up to the Koszul sign. -/
theorem detSES_nat_key (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (hf' : IsQIso dP' dQ' f'0 f'1)
    (c0 : f0 ∘ₗ SP.i0 = SQ.i0 ∘ₗ f'0) (c1 : f1 ∘ₗ SP.i1 = SQ.i1 ∘ₗ f'1)
    (c0' : SQ.π0 ∘ₗ f0 = f''0 ∘ₗ SP.π0) (c1' : SQ.π1 ∘ₗ f1 = f''1 ∘ₗ SP.π1)
    (hp'0 : HasRank (R := R) P'0 p'0) (hp'1 : HasRank (R := R) P'1 p'1)
    (hp''0 : HasRank (R := R) P''0 p''0) (hp''1 : HasRank (R := R) P''1 p''1)
    (hq'0 : HasRank (R := R) Q'0 q'0) (hq'1 : HasRank (R := R) Q'1 q'1)
    (hq''0 : HasRank (R := R) Q''0 q''0) (hq''1 : HasRank (R := R) Q''1 q''1)
    (σ' : Q'1 →ₗ[R] P'1 × Q'0) (hσ' : coneOut dQ' f'1 ∘ₗ σ' = LinearMap.id)
    (σ'' : Q''1 →ₗ[R] P''1 × Q''0) (hσ'' : coneOut dQ'' f''1 ∘ₗ σ'' = LinearMap.id) :
    ∃ σ : Q1 →ₗ[R] P1 × Q0, coneOut dQ f1 ∘ₗ σ = LinearMap.id ∧
      ∀ (γ' : ⋀[R]^p'1 P'1) (γ'' : ⋀[R]^p''1 P''1) (β' : ⋀[R]^q'1 Q'1) (β'' : ⋀[R]^q''1 Q''1)
        (α' : ⋀[R]^p'0 P'0) (α'' : ⋀[R]^p''0 P''0) (δ' : ⋀[R]^q'0 Q'0) (δ'' : ⋀[R]^q''0 Q''0),
        ExteriorAlgebra.map (LinearMap.inl R P'1 Q'0) (γ' : ExteriorAlgebra R P'1) *
            ExteriorAlgebra.map (LinearMap.inr R P'1 Q'0) (δ' : ExteriorAlgebra R Q'0) =
          ExteriorAlgebra.map σ' (β' : ExteriorAlgebra R Q'1) *
            ExteriorAlgebra.map (coneIn dP' f'0) (α' : ExteriorAlgebra R P'0) →
        ExteriorAlgebra.map (LinearMap.inl R P''1 Q''0) (γ'' : ExteriorAlgebra R P''1) *
            ExteriorAlgebra.map (LinearMap.inr R P''1 Q''0) (δ'' : ExteriorAlgebra R Q''0) =
          ExteriorAlgebra.map σ'' (β'' : ExteriorAlgebra R Q''1) *
            ExteriorAlgebra.map (coneIn dP'' f''0) (α'' : ExteriorAlgebra R P''0) →
        ExteriorAlgebra.map (LinearMap.inl R P1 Q0)
            ((detMulEquiv SP.h1 hp'1 hp''1 (γ' ⊗ₜ γ'') : ⋀[R]^(p'1 + p''1) P1) :
              ExteriorAlgebra R P1) *
          ExteriorAlgebra.map (LinearMap.inr R P1 Q0)
            ((detMulEquiv SQ.h0 hq'0 hq''0 (δ' ⊗ₜ δ'') : ⋀[R]^(q'0 + q''0) Q0) :
              ExteriorAlgebra R Q0) =
        (-1 : R) ^ (q''1 * p'0 + q'0 * p''1) •
          (ExteriorAlgebra.map σ
            ((detMulEquiv SQ.h1 hq'1 hq''1 (β' ⊗ₜ β'') : ⋀[R]^(q'1 + q''1) Q1) :
              ExteriorAlgebra R Q1) *
          ExteriorAlgebra.map (coneIn dP f0)
            ((detMulEquiv SP.h0 hp'0 hp''0 (α' ⊗ₜ α'') : ⋀[R]^(p'0 + p''0) P0) :
              ExteriorAlgebra R P0)) := by
  obtain ⟨σ, hσ, hσj, hσs⟩ := exists_adapted_section SQ.h1 SP.h1.sec SP.h1.sec_spec SQ.h0.sec
    SQ.h0.sec_spec SQ.h1.sec SQ.h1.sec_spec σ' hσ' σ'' hσ'' c1 SQ.ci c1' SQ.cπ.symm
  refine ⟨σ, hσ, fun γ' γ'' β' β'' α' α'' δ' δ'' I' I'' => ?_⟩
  set J := SP.i1.prodMap SQ.i0
  set S := SP.h1.sec.prodMap SQ.h0.sec
  rw [detMulEquiv_ea SP.h1 hp'1 hp''1 _ SP.h1.sec_spec, detMulEquiv_ea SQ.h0 hq'0 hq''0 _ SQ.h0.sec_spec,
    detMulEquiv_ea SQ.h1 hq'1 hq''1 _ SQ.h1.sec_spec, detMulEquiv_ea SP.h0 hp'0 hp''0 _ SP.h0.sec_spec]
  simp only [map_mul, ea_map_map]
  rw [hσj, coneIn_comp_i0 SP SQ c0]
  -- the `'`-factor `X` (top degree in `P'¹ × Q'⁰`) and the `''`-factor `Y`
  have hA : HasRank (R := R) (P'1 × Q'0) (q'1 + p'0) := fun p => by
    rw [rankAtStalk_prod, Pi.add_apply, hp'1 p, hq'0 p]
    have := hf'.euler hp'0 hp'1 hq'0 hq'1
    omega
  set X := wedge q'1 p'0 (exteriorPower.map q'1 σ' β') (exteriorPower.map p'0 (coneIn dP' f'0) α')
  set Y := wedge q''1 p''0 (exteriorPower.map q''1 (LinearMap.inl R Q''1 P''0) β'')
    (exteriorPower.map p''0 (LinearMap.inr R Q''1 P''0) α'')
  set G := (σ ∘ₗ SQ.h1.sec).coprod (coneIn dP f0 ∘ₗ SP.h0.sec)
  set G' := (S ∘ₗ σ'').coprod (S ∘ₗ coneIn dP'' f''0)
  have hX : ExteriorAlgebra.map J (X : ExteriorAlgebra R (P'1 × Q'0)) =
      ExteriorAlgebra.map (J ∘ₗ σ') (β' : ExteriorAlgebra R Q'1) *
        ExteriorAlgebra.map (J ∘ₗ coneIn dP' f'0) (α' : ExteriorAlgebra R P'0) := by
    rw [wedge_coe, coe_map, coe_map, map_mul, ea_map_map, ea_map_map]
  have hX' : ExteriorAlgebra.map J (X : ExteriorAlgebra R (P'1 × Q'0)) =
      ExteriorAlgebra.map (J ∘ₗ LinearMap.inl R P'1 Q'0) (γ' : ExteriorAlgebra R P'1) *
        ExteriorAlgebra.map (J ∘ₗ LinearMap.inr R P'1 Q'0) (δ' : ExteriorAlgebra R Q'0) := by
    rw [wedge_coe, coe_map, coe_map, ← I', map_mul, ea_map_map, ea_map_map]
  have hY : ExteriorAlgebra.map G (Y : ExteriorAlgebra R (Q''1 × P''0)) =
      ExteriorAlgebra.map (σ ∘ₗ SQ.h1.sec) (β'' : ExteriorAlgebra R Q''1) *
        ExteriorAlgebra.map (coneIn dP f0 ∘ₗ SP.h0.sec) (α'' : ExteriorAlgebra R P''0) := by
    rw [wedge_coe, coe_map, coe_map, map_mul, ea_map_map, ea_map_map, LinearMap.coprod_inl,
      LinearMap.coprod_inr]
  have hY' : ExteriorAlgebra.map G' (Y : ExteriorAlgebra R (Q''1 × P''0)) =
      ExteriorAlgebra.map (S ∘ₗ LinearMap.inl R P''1 Q''0) (γ'' : ExteriorAlgebra R P''1) *
        ExteriorAlgebra.map (S ∘ₗ LinearMap.inr R P''1 Q''0) (δ'' : ExteriorAlgebra R Q''0) := by
    rw [wedge_coe, coe_map, coe_map, map_mul, ea_map_map, ea_map_map, LinearMap.coprod_inl,
      LinearMap.coprod_inr, ← ea_map_map, ← ea_map_map S, ← map_mul, ← I'', map_mul, ea_map_map,
      ea_map_map]
  have hg : ∀ v, ∃ t, G v = G' v + J t := fun v => by
    obtain ⟨t1, ht1⟩ := hσs v.1
    obtain ⟨t2, ht2⟩ := coneIn_sec SP SQ c0' SP.h0.sec SP.h0.sec_spec SP.h1.sec SP.h1.sec_spec
      SQ.h0.sec SQ.h0.sec_spec v.2
    refine ⟨t1 + t2, ?_⟩
    simp only [G, G', LinearMap.coprod_apply, LinearMap.comp_apply, map_add]
    rw [ht1, ht2]
    abel
  have habs := eaMap_absorb hA J G' G hg X Y
  have e1 : LinearMap.inl R P1 Q0 ∘ₗ SP.i1 = J ∘ₗ LinearMap.inl R P'1 Q'0 := by ext <;> simp [J]
  have e2 : LinearMap.inl R P1 Q0 ∘ₗ SP.h1.sec = S ∘ₗ LinearMap.inl R P''1 Q''0 := by
    ext <;> simp [S]
  have e3 : LinearMap.inr R P1 Q0 ∘ₗ SQ.i0 = J ∘ₗ LinearMap.inr R P'1 Q'0 := by ext <;> simp [J]
  have e4 : LinearMap.inr R P1 Q0 ∘ₗ SQ.h0.sec = S ∘ₗ LinearMap.inr R P''1 Q''0 := by
    ext <;> simp [S]
  rw [e1, e2, e3, e4]
  -- move the factors into place
  rw [swap_mid _ _ _ _ _ (ea_mul_comm (σ ∘ₗ SQ.h1.sec) (J ∘ₗ coneIn dP' f'0) β'' α'),
    swap_mid _ _ _ _ _ (ea_mul_comm (S ∘ₗ LinearMap.inl R P''1 Q''0)
      (J ∘ₗ LinearMap.inr R P'1 Q'0) γ'' δ'), ← hX, ← hY, habs, hX', hY', smul_smul]
  congr 1
  rw [mul_comm p''1 q'0]
  exact neg_one_pow_shift _ _

end Nat

end ArithCoh.Deligne
