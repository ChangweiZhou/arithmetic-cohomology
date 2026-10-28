import RequestProject.Deligne.P1Var2

/-!
# The divisor step (7.2.1) for arbitrary perfect models (D4c-4, part 1)

Over any nontrivial commutative ring `R` (universe `u`). This generalizes D4c-1's
`p1DivisorDet` from the Laurent models of `ℙ¹` to arbitrary models.

* **`divisorDetOfModels`**. Take two-chart data `(M₀, M₁, M₀₁; r₀, r₁)` of `M`, with `M₀` a
  module over the chart ring `A₀`, and an effective divisor `D ⊂ U₀`. Take **any** perfect model
  `P → C(M)` and **any** perfect model `P' → C(M(−D))` whose `P'¹` has a finite basis. Then
  `det P ≃ det P' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`.
  - The proof moves `P'¹` to `Rᵏ` by the basis, takes D4b-1's compatible fibre-product models
    with that `H¹` lift, and applies `twoChart_detDivisor`.
  - D1c's `modelIso` then returns to the given models, so the result is canonical in the models.
* **Twists by the local equation** (`M₀ = A₀`):
  - `resD_self_eq_zero_iff`: `𝒪(−D)(U₀) = f·A₀`;
  - `twistSelf`: `A₀ ≃ f·A₀`;
  - `odSelf`: `𝒪_D ≅ 𝒪_D ⊗ A₀`, with its finiteness, projectivity and rank (`hasRank_odSelf`).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

/-! ### Twisting by the local equation -/

section Twist

variable {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)

lemma resD_self_eq_zero_iff (p : A0) :
    resD (R := R) D (M0 := A0) p = 0 ↔ ∃ g, p = D.f * g := by
  constructor
  · intro h
    have h' := congrArg (TensorProduct.rid A0 (A0 ⧸ Ideal.span {D.f})) h
    rw [LinearEquiv.map_zero] at h'
    change TensorProduct.rid A0 _ ((1 : A0 ⧸ Ideal.span {D.f}) ⊗ₜ[A0] p) = 0 at h'
    rw [TensorProduct.rid_tmul] at h'
    change Ideal.Quotient.mk _ (p * 1) = 0 at h'
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h'
    obtain ⟨g, hg⟩ := h'
    exact ⟨g, by rw [← hg, mul_comm]⟩
  · rintro ⟨g, rfl⟩
    change (1 : A0 ⧸ Ideal.span {D.f}) ⊗ₜ[A0] (D.f * g) = 0
    rw [show D.f * g = (D.f * g) • (1 : A0) from (mul_one _).symm, ← TensorProduct.smul_tmul]
    change (Ideal.Quotient.mk (Ideal.span {D.f}) ((D.f * g) * 1)) ⊗ₜ[A0] (1 : A0) = 0
    have hz : Ideal.Quotient.mk (Ideal.span {D.f}) (D.f * g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨g, mul_comm _ _⟩)
    rw [mul_one, hz, TensorProduct.zero_tmul]

/-- Multiplication by the local equation, `A₀ → 𝒪(−D)(U₀)`. -/
def mulF : A0 →ₗ[R] twist0 (R := R) D (M0 := A0) where
  toFun g := ⟨D.f * g, (resD_self_eq_zero_iff D _).mpr ⟨g, rfl⟩⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm c D.f a)

/-- **`A₀ ≅ f·A₀ = 𝒪(−D)(U₀)`.** -/
def twistSelf : A0 ≃ₗ[R] twist0 (R := R) D (M0 := A0) :=
  LinearEquiv.ofBijective (mulF D)
    ⟨fun _ _ h => D.reg (congrArg Subtype.val h), fun p => by
      obtain ⟨g, hg⟩ := (resD_self_eq_zero_iff D p.1).mp p.2
      exact ⟨g, Subtype.ext hg.symm⟩⟩

lemma twistSelf_apply (g : A0) : (twistSelf D g : A0) = D.f * g := rfl

/-- `𝒪_D ≅ 𝒪_D ⊗ A₀` (the chart frame `1`). -/
def odSelf : (A0 ⧸ Ideal.span {D.f}) ≃ₗ[R] (A0 ⧸ Ideal.span {D.f}) ⊗[A0] A0 :=
  (D.frameD (LinearEquiv.refl A0 A0)).restrictScalars R

instance finite_odSelf : Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] A0) :=
  Module.Finite.equiv (odSelf D)
instance projective_odSelf : Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] A0) :=
  Module.Projective.of_equiv (odSelf D)

lemma hasRank_odSelf : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] A0) D.deg :=
  HasRank.of_equiv (odSelf D) D.rank

instance invertible_pairingSelf : Module.Invertible R (D.pairing A0) :=
  .congr (D.pairingFrame (LinearEquiv.refl A0 A0))

instance invertible_detOD : Module.Invertible R (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f})) :=
  invertible_of_hasRank_one (hasRank_det _ D.rank)

end Twist

/-! ### The divisor step for arbitrary models -/

section Models

variable [Nontrivial R] {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module A0 M0] [Module R M0] [IsScalarTower R A0 M0]
  [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
  (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01)
  {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]

set_option maxHeartbeats 4000000 in
/-- **(7.2.1) for `𝒪(D)` on arbitrary perfect models**: for a model `P → C(M)` and a model
`Q → C(M(−D))` (with a finite basis of `Q¹`),
`det P ≃ det Q ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`. -/
def divisorDetOfModels {n : ℕ} (b : Basis (Fin n) R Q1)
    {dQ : Q0 →ₗ[R] Q1} {v0 : Q0 →ₗ[R] twist0 (R := R) D (M0 := M0) × M1} {v1 : Q1 →ₗ[R] M01}
    (hT : IsQIso dQ (cechTw (R := R) D r0 r1) v0 v1)
    {dP : P0 →ₗ[R] P1} {u0 : P0 →ₗ[R] M0 × M1} {u1 : P1 →ₗ[R] M01}
    (hP : IsQIso dP (cech2 r0 r1) u0 u1) {p0 p1 q0 q1 : ℕ}
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hM : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0) D.deg) :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R] detCx (R := R) Q0 Q1 q0 q1 ⊗[R]
      (⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}) ⊗[R] D.pairing M0) := by
  -- the model of `C(M(−D))` with `Q¹ = Rⁿ`
  have hT' : IsQIso (b.equivFun.toLinearMap ∘ₗ dQ) (cechTw (R := R) D r0 r1)
      (v0 ∘ₗ (LinearEquiv.refl R Q0).toLinearMap) (v1 ∘ₗ b.equivFun.symm.toLinearMap) :=
    (isQIso_of_iso (LinearEquiv.refl R Q0) b.equivFun.symm
      (LinearMap.ext fun x => by simp)).comp hT
  let f : (Fin n → R) →ₗ[R] M01 := v1 ∘ₗ b.equivFun.symm.toLinearMap
  have hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c := fun z => by
    obtain ⟨⟨y, c⟩, hyc⟩ := hT'.surj z
    exact ⟨y, c, hyc.symm⟩
  have hf' : ∀ z, ∃ y c, z = f y - cech2 r0 r1 c := fun z => by
    obtain ⟨y, c, hc⟩ := hf z
    exact ⟨y, incl0 (R := R) D c, hc⟩
  let eT := fpEquiv hT'
  haveI : Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f) := Module.Finite.equiv eT
  haveI : Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f) := Module.Projective.of_equiv eT
  have hA0 : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) q0 := HasRank.of_equiv eT hQ0
  have hses := fp_ses D r0 r1 f hf
  haveI := hses.finite
  haveI := hses.projective
  have hB := hses.hasRank hA0 hM
  have hk : HasRank (R := R) (Fin n → R) n := hasRank_of_basis (Pi.basisFun R _)
  exact (modelIso hP (fp_isQIso (cech2 r0 r1) f hf') hP0 hP1 hB hk).trans
    ((twoChart_detDivisor D r0 r1 f hf hA0 hM).trans
      (LinearEquiv.rTensor _ (modelIso (fp_isQIso _ f hf) hT hA0 hk hQ0 hQ1)))

end Models

end ArithCoh.Deligne
