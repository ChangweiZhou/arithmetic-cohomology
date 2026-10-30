import RequestProject.Deligne.VecBundleSESPush

/-!
# The Koszul-corrected additivity isomorphism `detSESK` and its naturality (§9 inputs, B3c)

D4a's `detSES : det K' ⊗ det K'' ≃ det K` (`Hom(det P'¹, det P'⁰) ⊗ Hom(det P''¹, det P''⁰)
→ Hom(det P¹, det P⁰)`, `φ' ⊗ φ'' ↦ (γ'γ'' ↦ φ'γ' · φ''γ'')`) carries no Koszul sign, and it is
**not** natural for D1c's normalized `detQ` (a counterexample: `P' = (R → R)`, `Q' = 0`,
`P'' = Q'' = (R → R)`, where the two sides differ by `−1`).

**Convention.** `detSESK := (-1)^{p'₀ (p''₀ + p''₁)} · detSES`, where `p'₀ = rk P'⁰` and
`p''₀ + p''₁ ≡ χ(K'')` (mod 2). This is the Knudsen–Mumford sign of the interchange of
`det P'⁰` with `det K''` (only its parity matters).

**`detQ_detSESK`**: for a map of short exact sequences of perfect complexes which is a
quasi-isomorphism on all three terms,
`detQ f ∘ detSESK_P = detSESK_Q ∘ (detQ f' ⊗ detQ f'')`, strictly. The proof is D3's
`pushQ_detSES` plus the parity identity (`detQ_sign_parity`), which uses only the Euler
characteristic of `f''`.

General: any nontrivial commutative ring, all ranks.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-- The parity identity relating the signs of `detQ`, `pushQ_detSES` and `detSESK`. -/
lemma detQ_sign_parity (p'0 p''0 p''1 q'0 q''0 q''1 : ℕ)
    (e'' : p''0 + q''1 = p''1 + q''0) :
    (-1 : R) ^ ((q'0 + q''0) * (p'0 + p''0 + 1) + p'0 * (p''0 + p''1) +
        (q''1 * p'0 + q'0 * p''1)) =
      (-1 : R) ^ (q'0 * (q''0 + q''1) + q'0 * (p'0 + 1) + q''0 * (p''0 + 1)) := by
  rw [neg_one_pow_eq_pow_mod_two (R := R),
    neg_one_pow_eq_pow_mod_two (R := R) (n := q'0 * (q''0 + q''1) + q'0 * (p'0 + 1) +
      q''0 * (p''0 + 1))]
  congr 1
  have h : (((q'0 + q''0) * (p'0 + p''0 + 1) + p'0 * (p''0 + p''1) +
      (q''1 * p'0 + q'0 * p''1) : ℕ) : ℤ) =
      ((q'0 * (q''0 + q''1) + q'0 * (p'0 + 1) + q''0 * (p''0 + 1) : ℕ) : ℤ) +
        2 * ((p'0 : ℤ) * (p''1 + q''0) + q'0 * (p''0 - q''0)) := by
    have e : (p''0 : ℤ) + q''1 = p''1 + q''0 := by exact_mod_cast e''
    push_cast
    linear_combination ((p'0 : ℤ) - q'0) * e
  have h2 := congrArg (· % 2) h
  simp only [Int.add_mul_emod_self_left] at h2
  exact_mod_cast h2

section K

variable {P'0 P'1 P0 P1 P''0 P''1 : Type*}
  [AddCommGroup P'0] [Module R P'0] [AddCommGroup P'1] [Module R P'1]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P''0] [Module R P''0] [AddCommGroup P''1] [Module R P''1]
  [Module.Finite R P'0] [Module.Projective R P'0] [Module.Finite R P'1] [Module.Projective R P'1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R P''0] [Module.Projective R P''0] [Module.Finite R P''1]
  [Module.Projective R P''1]
  {dP' : P'0 →ₗ[R] P'1} {dP : P0 →ₗ[R] P1} {dP'' : P''0 →ₗ[R] P''1}
  {p'0 p'1 p''0 p''1 : ℕ}

/-- **The Koszul-corrected additivity isomorphism** `det K' ⊗ det K'' ≃ det K` of a short exact
sequence of perfect two-term complexes: `(-1)^{p'₀ (p''₀ + p''₁)} · detSES`. -/
def detSESK (S : CxSES dP' dP dP'') (hp'0 : HasRank (R := R) P'0 p'0)
    (hp'1 : HasRank (R := R) P'1 p'1) (hp''0 : HasRank (R := R) P''0 p''0)
    (hp''1 : HasRank (R := R) P''1 p''1) :
    detCx (R := R) P'0 P'1 p'0 p'1 ⊗[R] detCx (R := R) P''0 P''1 p''0 p''1 ≃ₗ[R]
      detCx (R := R) P0 P1 (p'0 + p''0) (p'1 + p''1) :=
  detSES S.h0 S.h1 hp'0 hp''0 hp'1 hp''1 ≪≫ₗ
    LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (p'0 * (p''0 + p''1)))

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] in
lemma detSESK_apply (S : CxSES dP' dP dP'') (hp'0 : HasRank (R := R) P'0 p'0)
    (hp'1 : HasRank (R := R) P'1 p'1) (hp''0 : HasRank (R := R) P''0 p''0)
    (hp''1 : HasRank (R := R) P''1 p''1) (x) :
    detSESK S hp'0 hp'1 hp''0 hp''1 x =
      (-1 : R) ^ (p'0 * (p''0 + p''1)) • detSES S.h0 S.h1 hp'0 hp''0 hp'1 hp''1 x := by
  simp only [detSESK, LinearEquiv.trans_apply]
  change (((-1 : Rˣ) ^ (p'0 * (p''0 + p''1))) • _ : detCx (R := R) P0 P1 _ _) = _
  rw [Units.smul_def]
  simp

end K

section Nat

variable {P'0 P'1 P0 P1 P''0 P''1 Q'0 Q'1 Q0 Q1 Q''0 Q''1 : Type*}
  [AddCommGroup P'0] [Module R P'0] [AddCommGroup P'1] [Module R P'1]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P''0] [Module R P''0] [AddCommGroup P''1] [Module R P''1]
  [AddCommGroup Q'0] [Module R Q'0] [AddCommGroup Q'1] [Module R Q'1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup Q''0] [Module R Q''0] [AddCommGroup Q''1] [Module R Q''1]
  [Module.Finite R P'0] [Module.Projective R P'0] [Module.Finite R P'1]
  [Module.Projective R P'1] [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] [Module.Finite R P''0] [Module.Projective R P''0] [Module.Finite R P''1]
  [Module.Projective R P''1] [Module.Finite R Q'0] [Module.Projective R Q'0] [Module.Finite R Q'1]
  [Module.Projective R Q'1] [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1]
  [Module.Projective R Q1] [Module.Finite R Q''0] [Module.Projective R Q''0] [Module.Finite R Q''1]
  [Module.Projective R Q''1]
  {dP' : P'0 →ₗ[R] P'1} {dP : P0 →ₗ[R] P1} {dP'' : P''0 →ₗ[R] P''1}
  {dQ' : Q'0 →ₗ[R] Q'1} {dQ : Q0 →ₗ[R] Q1} {dQ'' : Q''0 →ₗ[R] Q''1}
  {f'0 : P'0 →ₗ[R] Q'0} {f'1 : P'1 →ₗ[R] Q'1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}
  {f''0 : P''0 →ₗ[R] Q''0} {f''1 : P''1 →ₗ[R] Q''1}
  {p'0 p'1 p''0 p''1 q'0 q'1 q''0 q''1 : ℕ} [Nontrivial R]

/-- **Strict naturality of `detSESK`** for D1c's `detQ` (Deligne's (4.3)(a) for the
determinant of perfect two-term complexes): along a map of short exact sequences which is a
quasi-isomorphism on all three terms, `detQ f ∘ detSESK = detSESK ∘ (detQ f' ⊗ detQ f'')`. -/
theorem detQ_detSESK (SP : CxSES dP' dP dP'') (SQ : CxSES dQ' dQ dQ'')
    (hf' : IsQIso dP' dQ' f'0 f'1) (hf : IsQIso dP dQ f0 f1) (hf'' : IsQIso dP'' dQ'' f''0 f''1)
    (c0 : f0 ∘ₗ SP.i0 = SQ.i0 ∘ₗ f'0) (c1 : f1 ∘ₗ SP.i1 = SQ.i1 ∘ₗ f'1)
    (c0' : SQ.π0 ∘ₗ f0 = f''0 ∘ₗ SP.π0) (c1' : SQ.π1 ∘ₗ f1 = f''1 ∘ₗ SP.π1)
    (hp'0 : HasRank (R := R) P'0 p'0) (hp'1 : HasRank (R := R) P'1 p'1)
    (hp''0 : HasRank (R := R) P''0 p''0) (hp''1 : HasRank (R := R) P''1 p''1)
    (hq'0 : HasRank (R := R) Q'0 q'0) (hq'1 : HasRank (R := R) Q'1 q'1)
    (hq''0 : HasRank (R := R) Q''0 q''0) (hq''1 : HasRank (R := R) Q''1 q''1)
    (hP0 : HasRank (R := R) P0 (p'0 + p''0)) (hP1 : HasRank (R := R) P1 (p'1 + p''1))
    (hQ0 : HasRank (R := R) Q0 (q'0 + q''0)) (hQ1 : HasRank (R := R) Q1 (q'1 + q''1))
    (x : detCx (R := R) P'0 P'1 p'0 p'1 ⊗[R] detCx (R := R) P''0 P''1 p''0 p''1) :
    detQ hf hP0 hP1 hQ0 hQ1 (detSESK SP hp'0 hp'1 hp''0 hp''1 x) =
      detSESK SQ hq'0 hq'1 hq''0 hq''1
        (TensorProduct.map (detQ hf' hp'0 hp'1 hq'0 hq'1).toLinearMap
          (detQ hf'' hp''0 hp''1 hq''0 hq''1).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.map_zero,
      LinearEquiv.map_zero]
  | add x y hx hy => rw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hy, LinearMap.map_add,
      LinearEquiv.map_add]
  | tmul φ' φ'' =>
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe, detSESK_apply,
      detSESK_apply, detQ_apply, detQ_apply, detQ_apply, LinearEquiv.map_smul,
      pushQ_detSES SP SQ hf' hf hf'' c0 c1 c0' c1' hp'0 hp'1 hp''0 hp''1 hq'0 hq'1 hq''0 hq''1
        hP0 hP1 hQ0 hQ1, smul_tmul, tmul_smul, LinearEquiv.map_smul, tmul_smul,
      LinearEquiv.map_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add, detQ_sign_parity (R := R) p'0 p''0 p''1 q'0 q''0 q''1
        (hf''.euler hp''0 hp''1 hq''0 hq''1)]

end Nat

end ArithCoh.Deligne
