import RequestProject.Deligne.GenDivisor

/-!
# Canonicity of divisor steps (D3d-2a)

D3b-2's divisor step `GDiv.step : λ(B) ≃ λ(B') ⊗ det V` is computed from fibre-product models
whose window is the model of `B'`. This file determines how it depends on that choice, and
defines the model-independent normalization.

* **`detQ_acyclic`** (`isQIso_of_acyclic`): for an inclusion of two-term complexes whose cokernel
  `Q` is acyclic (`d_Q` an isomorphism), `detQ j φ = detSES(φ ⊗ ⋀ d_Q⁻¹)`, with no sign.
* `detMul_twoFilt`, **`detSES_twoFilt`**: two filtrations `A ⊂ B ⊂ D`, `A ⊂ C ⊂ D` with the
  same graded pieces `Q`, `V` give determinant isomorphisms differing by the Koszul sign
  `(−1)^{q₀v₀ + q₁v₁}`. `detSES'` is `detSES` with flexible rank numerals.
* `m_sesW`, **`stepW`**: the divisor step computed with an arbitrary window `f` for `B'`.
  `step_eq_stepW` is `rfl`.
* **`stepW_extend`**: extending the window by `l` columns multiplies the step by `(−1)^{lv}`.
  So `GDiv.step` depends on the model of `B'` through a sign.
* **`stepW_indep`**, `stepN`, **`stepN_eq_stepW`**: `(−1)^{kv} stepW f` does not depend on the
  window `f` (size `k`). The normalized step `stepN = (−1)^{nv} step` is model-independent.
-/

noncomputable section

open TensorProduct exteriorPower Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Inclusions with acyclic cokernel -/

lemma coe_map_wedge {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) {a c : ℕ} (x : ⋀[R]^a M) (y : ⋀[R]^c M) :
    ((map (a + c) g (wedge a c x y) : ⋀[R]^(a + c) N) : ExteriorAlgebra R N) =
      ((map a g x : ⋀[R]^a N) : ExteriorAlgebra R N) * (map c g y : ⋀[R]^c N) := by
  rw [coe_map, wedge_coe, map_mul, ← coe_map, ← coe_map]

section Acyclic

variable {R : Type u} [CommRing R] [Nontrivial R]
  {P0 P1 T0 T1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {d : P0 →ₗ[R] P1} {dT : T0 →ₗ[R] T1} {j0 : P0 →ₗ[R] T0} {j1 : P1 →ₗ[R] T1}
  {π0 : T0 →ₗ[R] Q0} {π1 : T1 →ₗ[R] Q1}
  (h0 : ShortExact j0 π0) (h1 : ShortExact j1 π1) (eQ : Q0 ≃ₗ[R] Q1)
  (hj : dT ∘ₗ j0 = j1 ∘ₗ d) (hπ : π1 ∘ₗ dT = eQ.toLinearMap ∘ₗ π0)

include h0 h1 hj hπ in
/-- **An inclusion with acyclic cokernel is a quasi-isomorphism.** -/
theorem isQIso_of_acyclic : IsQIso d dT j0 j1 := by
  refine ⟨fun x y hxy => h0.inj (congrArg Prod.snd hxy), fun y => ?_, fun z => ?_⟩
  · obtain ⟨a, t⟩ := y
    simp only [coneOut_apply, sub_eq_zero, Set.mem_range, coneIn_apply, Prod.mk.injEq]
    constructor
    · intro hy
      have ht : π0 t = 0 := by
        apply eQ.injective
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, ← hπ, LinearMap.comp_apply,
          ← hy]
        exact (h1.exact _).mpr ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := (h0.exact t).mp ht
      refine ⟨x, h1.inj ?_, rfl⟩
      rw [hy]; exact (LinearMap.congr_fun hj x).symm
    · rintro ⟨x, rfl, rfl⟩
      exact (LinearMap.congr_fun hj x).symm
  · obtain ⟨t, ht⟩ := h0.surj (eQ.symm (π1 z))
    have hw : π1 (z - dT t) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply π1 dT, hπ, LinearMap.comp_apply, ht]; simp
    obtain ⟨a, ha⟩ := (h1.exact _).mp hw
    exact ⟨(a, -t), by simp [coneOut_apply, ha]⟩

variable {p0 p1 k : ℕ} (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
  (hQ0 : HasRank (R := R) Q0 k) (hQ1 : HasRank (R := R) Q1 k)
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R T0] [Module.Projective R T0] [Module.Finite R T1] [Module.Projective R T1]

set_option maxHeartbeats 4000000 in
/-- **`detQ` of an inclusion with acyclic cokernel `Q` is `detSES` with `det Q` trivialized by
`d_Q`**: `detQ j φ = detSES (φ ⊗ ⋀(d_Q⁻¹))`, with no sign. -/
theorem detQ_acyclic (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ (isQIso_of_acyclic h0 h1 eQ hj hπ) hP0 hP1 (h0.hasRank hP0 hQ0) (h1.hasRank hP1 hQ1) φ =
      detSES h0 h1 hP0 hQ0 hP1 hQ1 (φ ⊗ₜ map k eQ.symm.toLinearMap) := by
  have hq := isQIso_of_acyclic h0 h1 eQ hj hπ
  have hT0 := h0.hasRank hP0 hQ0
  have hT1 := h1.hasRank hP1 hQ1
  set ψ := detSES h0 h1 hP0 hQ0 hP1 hQ1 (φ ⊗ₜ map k eQ.symm.toLinearMap)
  -- sections
  set s0 := h0.sec
  have hs0 : π0 ∘ₗ s0 = LinearMap.id := h0.sec_spec
  set s1 : Q1 →ₗ[R] T1 := dT ∘ₗ s0 ∘ₗ eQ.symm.toLinearMap
  have hs1 : π1 ∘ₗ s1 = LinearMap.id := by
    ext q
    simp only [s1, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← LinearMap.comp_apply π1 dT, hπ, LinearMap.comp_apply, ← LinearMap.comp_apply π0 s0, hs0]
    simp
  set r1 := LinearMap.fst R P1 Q1 ∘ₗ h1.splitEquiv.toLinearMap
  have hr1 : r1 ∘ₗ j1 = LinearMap.id := h1.retraction
  let σ : T1 →ₗ[R] P1 × T0 :=
    LinearMap.prod (r1 ∘ₗ (LinearMap.id - s1 ∘ₗ π1)) (-(s0 ∘ₗ eQ.symm.toLinearMap ∘ₗ π1))
  have hσ : coneOut dT j1 ∘ₗ σ = LinearMap.id := by
    ext z
    show j1 (r1 (z - s1 (π1 z))) - dT (-(s0 (eQ.symm (π1 z)))) = z
    have hw : π1 (z - s1 (π1 z)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply π1 s1, hs1, LinearMap.id_apply, sub_self]
    obtain ⟨a, ha⟩ := (h1.exact _).mp hw
    rw [← ha, ← LinearMap.comp_apply r1 j1, hr1, LinearMap.id_apply, ha, map_neg, sub_neg_eq_add]
    show z - dT (s0 (eQ.symm (π1 z))) + dT (s0 (eQ.symm (π1 z))) = z
    abel
  have hπj : ∀ a, π1 (j1 a) = 0 := fun a => (h1.exact _).mpr ⟨a, rfl⟩
  have hπs : ∀ q, π1 (s1 q) = q := fun q => LinearMap.congr_fun hs1 q
  have hσj : σ ∘ₗ j1 = LinearMap.inl R P1 T0 := by
    refine LinearMap.ext fun a => Prod.ext ?_ ?_
    · show r1 (j1 a - s1 (π1 (j1 a))) = a
      rw [hπj, map_zero, sub_zero, ← LinearMap.comp_apply r1 j1, hr1]; rfl
    · show -(s0 (eQ.symm (π1 (j1 a)))) = 0
      rw [hπj]; simp
  have hσs : σ ∘ₗ s1 = -(LinearMap.inr R P1 T0 ∘ₗ s0 ∘ₗ eQ.symm.toLinearMap) := by
    refine LinearMap.ext fun q => Prod.ext ?_ ?_
    · show r1 (s1 q - s1 (π1 (s1 q))) = -0
      rw [hπs, sub_self, map_zero, neg_zero]
    · show -(s0 (eQ.symm (π1 (s1 q)))) = -(s0 (eQ.symm q))
      rw [hπs]
  -- the bilinear swap
  have hswap : ∀ γ β' : ⋀[R]^p1 P1,
      ((map p1 (LinearMap.inl R P1 T0) γ : ⋀[R]^p1 (P1 × T0)) : ExteriorAlgebra R (P1 × T0)) *
        ((map p0 (LinearMap.inr R P1 T0 ∘ₗ j0) (φ β') : ⋀[R]^p0 (P1 × T0)) :
          ExteriorAlgebra R (P1 × T0)) =
      ((map p1 (LinearMap.inl R P1 T0) β' : ⋀[R]^p1 (P1 × T0)) : ExteriorAlgebra R (P1 × T0)) *
        ((map p0 (LinearMap.inr R P1 T0 ∘ₗ j0) (φ γ) : ⋀[R]^p0 (P1 × T0)) :
          ExteriorAlgebra R (P1 × T0)) := by
    intro γ β'
    haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
    have := congrArg (TensorProduct.lift ((LinearMap.mul R (ExteriorAlgebra R (P1 × T0))).compl₁₂
      ((⋀[R]^p1 (P1 × T0)).subtype ∘ₗ map p1 (LinearMap.inl R P1 T0))
      ((⋀[R]^p0 (P1 × T0)).subtype ∘ₗ map p0 (LinearMap.inr R P1 T0 ∘ₗ j0))))
      (line_swap_map (R := R) φ γ β')
    simpa using this
  have key : pushQ hq hP0 hP1 hT0 hT1 φ = (-1 : R) ^ (k * (p0 + 1)) • ψ := by
    refine pushQ_unique _ _ _ _ _ φ _ fun γ β => ?_
    -- reduce to `β = β' ∧ s₁ β''`
    obtain ⟨t, rfl⟩ := (detMulEquiv h1 hP1 hQ1).surjective β
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, tmul_add, add_tmul, hx, hy]
    | tmul β' β'' =>
      apply (μsplit hP1 hT0).injective
      apply Subtype.ext
      rw [conePhi_spec hq hP0 hP1 hT0 hT1 σ hσ, μsplit_coe]
      have hψ : ψ (detMulEquiv h1 hP1 hQ1 (β' ⊗ₜ β'')) =
          detMulEquiv h0 hP0 hQ0 (φ β' ⊗ₜ map k eQ.symm.toLinearMap β'') := by
        rw [detSES_tmul]
      rw [LinearMap.smul_apply, hψ, detMulEquiv_apply_eq h1 hP1 hQ1 s1 hs1,
        detMulEquiv_apply_eq h0 hP0 hQ0 s0 hs0, detMul_tmul, detMul_tmul, map_smul,
        Submodule.coe_smul, coe_map_wedge, coe_map_wedge]
      simp only [map_map]
      rw [hσj, hσs, map_neg_pow, Submodule.coe_smul, ← LinearMap.comp_assoc]
      set Yv : ⋀[R]^k (P1 × T0) :=
        map k ((LinearMap.inr R P1 T0 ∘ₗ s0) ∘ₗ eQ.symm.toLinearMap) β''
      set Zv : ⋀[R]^p0 (P1 × T0) := map p0 (LinearMap.inr R P1 T0 ∘ₗ j0) (φ γ)
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, wedge_map_indep_mid hP1 (LinearMap.inl R P1 T0)
        (LinearMap.inr R P1 T0 ∘ₗ j0) (coneIn d j0) (fun v => ⟨d v, by ext <;> simp⟩),
        mul_assoc, mul_comm_graded Yv Zv, mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc,
        hswap]
      congr 1
      rw [← pow_add]; congr 1; ring
  rw [detQ_apply, key, smul_smul, ← pow_add]
  rw [show (p0 + k) * (p0 + 1) + k * (p0 + 1) = p0 * (p0 + 1) + 2 * (k * (p0 + 1)) by ring,
    ((Nat.even_mul_succ_self p0).add (even_two_mul _)).neg_one_pow, one_smul]

end Acyclic


/-! ### Two filtrations with the same graded pieces -/

section TwoFilt

variable {R : Type u} [CommRing R] {A B C D Q V : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup Q] [Module R Q] [AddCommGroup V] [Module R V]
  [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]
  (iAB : A →ₗ[R] B) (iAC : A →ₗ[R] C) (iBD : B →ₗ[R] D) (iCD : C →ₗ[R] D)
  (πDV : D →ₗ[R] V) (πDQ : D →ₗ[R] Q) (πCV : C →ₗ[R] V) (πBQ : B →ₗ[R] Q)

/-- **Two filtrations `A ⊂ B ⊂ D`, `A ⊂ C ⊂ D` with `B/A = D/C = Q`, `C/A = D/B = V`**: the two
determinant isomorphisms `det A ⊗ det Q ⊗ det V → det D` differ by the Koszul sign
`(−1)^{qv}` (compared in the exterior algebra). -/
theorem detMul_twoFilt {a q v : ℕ} (hB : HasRank (R := R) B (a + q))
    (hC : HasRank (R := R) C (a + v))
    (hcomm : iBD ∘ₗ iAB = iCD ∘ₗ iAC) (hD1 : Function.Exact iBD πDV)
    (hD2 : Function.Exact iCD πDQ) (hCV : πDV ∘ₗ iCD = πCV) (hBQ : πDQ ∘ₗ iBD = πBQ)
    (sQ : Q →ₗ[R] B) (hsQ : πBQ ∘ₗ sQ = LinearMap.id) (sV : V →ₗ[R] D)
    (hsV : πDV ∘ₗ sV = LinearMap.id) (sV' : V →ₗ[R] C) (hsV' : πCV ∘ₗ sV' = LinearMap.id)
    (sQ' : Q →ₗ[R] D) (hsQ' : πDQ ∘ₗ sQ' = LinearMap.id)
    (α : ⋀[R]^a A) (β : ⋀[R]^q Q) (γ : ⋀[R]^v V) :
    ((detMul iBD (a + q) v sV (detMul iAB a q sQ (α ⊗ₜ β) ⊗ₜ γ) : ⋀[R]^(a + q + v) D) :
        ExteriorAlgebra R D) =
      (-1 : R) ^ (q * v) •
        ((detMul iCD (a + v) q sQ' (detMul iAC a v sV' (α ⊗ₜ γ) ⊗ₜ β) : ⋀[R]^(a + v + q) D) :
          ExteriorAlgebra R D) := by
  have h1 : ∀ w, ∃ t, (iCD ∘ₗ sV') w = sV w + iBD t := by
    intro w
    have : πDV ((iCD ∘ₗ sV') w - sV w) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply πDV, ← LinearMap.comp_assoc, hCV,
        LinearMap.congr_fun hsV' w, ← LinearMap.comp_apply πDV sV, hsV, sub_self]
    obtain ⟨t, ht⟩ := (hD1 _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  have h2 : ∀ w, ∃ t, sQ' w = (iBD ∘ₗ sQ) w + iCD t := by
    intro w
    have : πDQ (sQ' w - (iBD ∘ₗ sQ) w) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply πDQ sQ', hsQ', ← LinearMap.comp_apply πDQ,
        ← LinearMap.comp_assoc, hBQ, LinearMap.congr_fun hsQ w, LinearMap.id_apply, sub_self]
    obtain ⟨t, ht⟩ := (hD2 _).mp this
    exact ⟨t, by rw [ht]; abel⟩
  have s1 := congrArg Subtype.val (wedge_map_indep iBD hB sV (iCD ∘ₗ sV') h1
    (wedge a q (map a iAB α) (map q sQ β)) γ)
  have s2 := congrArg Subtype.val (wedge_map_indep iCD hC (iBD ∘ₗ sQ) sQ' h2
    (wedge a v (map a iAC α) (map v sV' γ)) β)
  rw [wedge_coe, wedge_coe] at s1 s2
  rw [detMul_tmul, detMul_tmul, detMul_tmul, detMul_tmul, wedge_coe, wedge_coe, ← s1, s2,
    map_wedge, map_wedge, wedge_coe, wedge_coe, map_map, map_map, map_map, map_map, hcomm,
    mul_assoc, mul_comm_graded (map q (iBD ∘ₗ sQ) β), mul_smul_comm, ← mul_assoc]

end TwoFilt


/-! ### `detSES` with flexible rank numerals; the `3 × 3` compatibility -/

section SES3

variable {R : Type u} [CommRing R] [Nontrivial R]

section Flex

variable {P0' P1' P0 P1 P0'' P1'' : Type u} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
  [Module R P1'] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1''] [Module R P1'']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R P0''] [Module.Projective R P0''] [Module.Finite R P1'']
  [Module.Projective R P1'']
  {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] P0''} {i1 : P1' →ₗ[R] P1} {π1 : P1 →ₗ[R] P1''}
  {a0 c0 a1 c1 : ℕ}

/-- `detSES` with the rank numerals of the middle term given by equations. -/
def detSES' (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) {n0 n1 : ℕ}
    (e0 : a0 + c0 = n0) (e1 : a1 + c1 = n1) :
    detCx (R := R) P0' P1' a0 a1 ⊗[R] detCx (R := R) P0'' P1'' c0 c1 ≃ₗ[R]
      detCx (R := R) P0 P1 n0 n1 := by
  subst e0 e1; exact detSES h0 h1 hA0 hC0 hA1 hC1

lemma detSES'_rfl (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) :
    detSES' h0 h1 hA0 hC0 hA1 hC1 rfl rfl = detSES h0 h1 hA0 hC0 hA1 hC1 := rfl

lemma detSES'_apply (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) {n0 n1 : ℕ}
    (e0 : a0 + c0 = n0) (e1 : a1 + c1 = n1) (x) (δ : ⋀[R]^n1 P1) :
    detSES' h0 h1 hA0 hC0 hA1 hC1 e0 e1 x δ =
      castExt e0 (detSES h0 h1 hA0 hC0 hA1 hC1 x (castExt e1.symm δ)) := by
  subst e0 e1; rfl

end Flex

variable {A0 B0 C0 D0 Q0 V0 A1 B1 C1 D1 Q1 V1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup B0] [Module R B0] [AddCommGroup C0] [Module R C0]
  [AddCommGroup D0] [Module R D0] [AddCommGroup Q0] [Module R Q0] [AddCommGroup V0] [Module R V0]
  [AddCommGroup A1] [Module R A1] [AddCommGroup B1] [Module R B1] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D1] [Module R D1] [AddCommGroup Q1] [Module R Q1] [AddCommGroup V1] [Module R V1]
  [Module.Finite R A0] [Module.Projective R A0] [Module.Finite R B0] [Module.Projective R B0]
  [Module.Finite R C0] [Module.Projective R C0] [Module.Finite R Q0] [Module.Projective R Q0]
  [Module.Finite R V0] [Module.Projective R V0]
  [Module.Finite R A1] [Module.Projective R A1] [Module.Finite R B1] [Module.Projective R B1]
  [Module.Finite R C1] [Module.Projective R C1] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R V1] [Module.Projective R V1]
  {iAB0 : A0 →ₗ[R] B0} {iAC0 : A0 →ₗ[R] C0} {iBD0 : B0 →ₗ[R] D0} {iCD0 : C0 →ₗ[R] D0}
  {πDV0 : D0 →ₗ[R] V0} {πDQ0 : D0 →ₗ[R] Q0} {πCV0 : C0 →ₗ[R] V0} {πBQ0 : B0 →ₗ[R] Q0}
  {iAB1 : A1 →ₗ[R] B1} {iAC1 : A1 →ₗ[R] C1} {iBD1 : B1 →ₗ[R] D1} {iCD1 : C1 →ₗ[R] D1}
  {πDV1 : D1 →ₗ[R] V1} {πDQ1 : D1 →ₗ[R] Q1} {πCV1 : C1 →ₗ[R] V1} {πBQ1 : B1 →ₗ[R] Q1}
  (AB0 : ShortExact iAB0 πBQ0) (AB1 : ShortExact iAB1 πBQ1)
  (AC0 : ShortExact iAC0 πCV0) (AC1 : ShortExact iAC1 πCV1)
  (BD0 : ShortExact iBD0 πDV0) (BD1 : ShortExact iBD1 πDV1)
  (CD0 : ShortExact iCD0 πDQ0) (CD1 : ShortExact iCD1 πDQ1)
  (hc0 : iBD0 ∘ₗ iAB0 = iCD0 ∘ₗ iAC0) (hc1 : iBD1 ∘ₗ iAB1 = iCD1 ∘ₗ iAC1)
  (hCV0 : πDV0 ∘ₗ iCD0 = πCV0) (hCV1 : πDV1 ∘ₗ iCD1 = πCV1)
  (hBQ0 : πDQ0 ∘ₗ iBD0 = πBQ0) (hBQ1 : πDQ1 ∘ₗ iBD1 = πBQ1)
  {a0 a1 q0 q1 v0 v1 : ℕ} (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
  (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
  (hV0 : HasRank (R := R) V0 v0) (hV1 : HasRank (R := R) V1 v1)

include hc0 hc1 hCV0 hCV1 hBQ0 hBQ1 in
set_option maxHeartbeats 4000000 in
/-- **The `3 × 3` compatibility of `detSES`** for two filtrations of a complex `D` with the same
graded pieces `Q` (first in `B`, last in `C`) and `V`: the two isomorphisms
`det A ⊗ det Q ⊗ det V → det D` differ by the Koszul sign `(−1)^{q₀v₀ + q₁v₁}`. -/
theorem detSES_twoFilt {n0 n1 : ℕ} (e0 : a0 + q0 + v0 = n0) (e1 : a1 + q1 + v1 = n1)
    (e0' : a0 + v0 + q0 = n0) (e1' : a1 + v1 + q1 = n1)
    (x : detCx (R := R) A0 A1 a0 a1) (q : detCx (R := R) Q0 Q1 q0 q1)
    (ν : detCx (R := R) V0 V1 v0 v1) :
    detSES' BD0 BD1 (AB0.hasRank hA0 hQ0) hV0 (AB1.hasRank hA1 hQ1) hV1 e0 e1
        (detSES AB0 AB1 hA0 hQ0 hA1 hQ1 (x ⊗ₜ q) ⊗ₜ ν) =
      (-1 : R) ^ (q0 * v0 + q1 * v1) •
        detSES' CD0 CD1 (AC0.hasRank hA0 hV0) hQ0 (AC1.hasRank hA1 hV1) hQ1 e0' e1'
          (detSES AC0 AC1 hA0 hV0 hA1 hV1 (x ⊗ₜ ν) ⊗ₜ q) := by
  haveI := AB0.finite; haveI := AB0.projective; haveI := AB1.finite; haveI := AB1.projective
  haveI := AC0.finite; haveI := AC0.projective; haveI := AC1.finite; haveI := AC1.projective
  haveI := BD1.finite; haveI := BD1.projective
  subst e0 e1
  have hB0 := AB0.hasRank hA0 hQ0
  have hB1 := AB1.hasRank hA1 hQ1
  have hC0 := AC0.hasRank hA0 hV0
  have hC1 := AC1.hasRank hA1 hV1
  refine LinearMap.ext fun δ => ?_
  obtain ⟨t, rfl⟩ := (detMulEquiv BD1 hB1 hV1).surjective δ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, LinearMap.smul_apply, smul_add] at hy hz ⊢; rw [hy, hz]
  | tmul β γ1 =>
    obtain ⟨s, rfl⟩ := (detMulEquiv AB1 hA1 hQ1).surjective β
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add, add_tmul, LinearMap.smul_apply, smul_add] at hy hz ⊢; rw [hy, hz]
    | tmul α1 β1 =>
      -- degree 1, in route-2 form
      have hδ : castExt e1'.symm (detMulEquiv BD1 hB1 hV1 (detMulEquiv AB1 hA1 hQ1 (α1 ⊗ₜ β1) ⊗ₜ γ1))
          = (-1 : R) ^ (q1 * v1) •
            detMulEquiv CD1 hC1 hQ1 (detMulEquiv AC1 hA1 hV1 (α1 ⊗ₜ γ1) ⊗ₜ β1) := by
        apply Subtype.ext
        rw [castExt_coe, Submodule.coe_smul]
        exact detMul_twoFilt iAB1 iAC1 iBD1 iCD1 πDV1 πDQ1 πCV1 πBQ1 hB1 hC1 hc1 BD1.exact
          CD1.exact hCV1 hBQ1 AB1.sec AB1.sec_spec BD1.sec BD1.sec_spec AC1.sec AC1.sec_spec
          CD1.sec CD1.sec_spec α1 β1 γ1
      rw [detSES'_rfl, LinearMap.smul_apply, detSES'_apply, hδ, map_smul, detSES_tmul, detSES_tmul,
        detSES_tmul, detSES_tmul, map_smul, smul_smul]
      apply Subtype.ext
      rw [Submodule.coe_smul, castExt_coe]
      have h0 : ((detMulEquiv BD0 hB0 hV0 (detMulEquiv AB0 hA0 hQ0 (x α1 ⊗ₜ q β1) ⊗ₜ ν γ1) :
          ⋀[R]^(a0 + q0 + v0) D0) : ExteriorAlgebra R D0) = (-1 : R) ^ (q0 * v0) •
          ((detMulEquiv CD0 hC0 hQ0 (detMulEquiv AC0 hA0 hV0 (x α1 ⊗ₜ ν γ1) ⊗ₜ q β1) :
            ⋀[R]^(a0 + v0 + q0) D0) : ExteriorAlgebra R D0) :=
        detMul_twoFilt iAB0 iAC0 iBD0 iCD0 πDV0 πDQ0 πCV0 πBQ0 hB0 hC0 hc0 BD0.exact
          CD0.exact hCV0 hBQ0 AB0.sec AB0.sec_spec BD0.sec BD0.sec_spec AC0.sec AC0.sec_spec
          CD0.sec CD0.sec_spec (x α1) (q β1) (ν γ1)
      rw [h0]
      congr 1
      rw [← pow_add, show q0 * v0 + q1 * v1 + q1 * v1 = q0 * v0 + 2 * (q1 * v1) by ring,
        pow_add, (even_two_mul _).neg_one_pow, mul_one]

end SES3


lemma HasRank.unique {R : Type u} [CommRing R] [Nontrivial R] {P : Type u} [AddCommGroup P]
    [Module R P] {a b : ℕ} (ha : HasRank (R := R) P a) (hb : HasRank (R := R) P b) : a = b := by
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
  rw [← ha p, hb p]

section AcyclicFlex

variable {R : Type u} [CommRing R] [Nontrivial R]
  {P0 P1 T0 T1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {d : P0 →ₗ[R] P1} {dT : T0 →ₗ[R] T1} {j0 : P0 →ₗ[R] T0} {j1 : P1 →ₗ[R] T1}
  {π0 : T0 →ₗ[R] Q0} {π1 : T1 →ₗ[R] Q1}
  (h0 : ShortExact j0 π0) (h1 : ShortExact j1 π1) (eQ : Q0 ≃ₗ[R] Q1)
  (hj : dT ∘ₗ j0 = j1 ∘ₗ d) (hπ : π1 ∘ₗ dT = eQ.toLinearMap ∘ₗ π0)
  {p0 p1 k : ℕ} (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
  (hQ0 : HasRank (R := R) Q0 k) (hQ1 : HasRank (R := R) Q1 k)
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R T0] [Module.Projective R T0] [Module.Finite R T1] [Module.Projective R T1]

include hj hπ in
/-- `detQ_acyclic` with flexible rank numerals for the target, and any proof of `IsQIso`. -/
theorem detQ_acyclic' (hq : IsQIso d dT j0 j1) {t0 t1 : ℕ} (hT0 : HasRank (R := R) T0 t0)
    (hT1 : HasRank (R := R) T1 t1) (e0 : p0 + k = t0) (e1 : p1 + k = t1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    detQ hq hP0 hP1 hT0 hT1 φ =
      detSES' h0 h1 hP0 hQ0 hP1 hQ1 e0 e1 (φ ⊗ₜ map k eQ.symm.toLinearMap) := by
  subst e0 e1
  exact detQ_acyclic h0 h1 eQ hj hπ hP0 hP1 hQ0 hQ1 φ

end AcyclicFlex

/-! ### Divisor steps with an arbitrary window -/

namespace GDiv

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B)
  {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)

/-- The model of `C(B')` with window `f` into the model of `C(B)` with window `ι₁ f`. -/
def mInclW : fpP0 (cech2 B'.r0 B'.r1) f →ₗ[R] fpP0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) :=
  LinearMap.codRestrict _ (LinearMap.prodMap LinearMap.id G.ι0 ∘ₗ (fpP0 _ _).subtype)
    (fun x => by
      have h := x.2
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h ⊢
      simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, Submodule.subtype_apply,
        LinearMap.id_apply]
      rw [← LinearMap.comp_apply (cech2 B.r0 B.r1), ← G.hι, LinearMap.comp_apply, ← map_sub, h,
        map_zero])

/-- The model of `C(B)` with window `ι₁ f` onto `V`. -/
def mProjW : fpP0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) →ₗ[R] G.V :=
  LinearMap.codRestrict _ (G.π0 ∘ₗ LinearMap.snd R _ _ ∘ₗ (fpP0 _ _).subtype) (fun x => by
    have h := x.2
    simp only [fpP0, LinearMap.mem_ker, coneOut_apply, sub_eq_zero] at h
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply]
    rw [← LinearMap.comp_apply G.dK, ← G.hπ, LinearMap.comp_apply, ← h, LinearMap.comp_apply]
    exact (G.ex1 _).mpr ⟨_, rfl⟩)

variable (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)

include hf in
lemma hfW : ∀ z, ∃ y c, z = (G.ι1 ∘ₗ f) y - cech2 B.r0 B.r1 c := fun z => by
  obtain ⟨c, hc⟩ := G.h1 z
  have h1 : G.π1 (z - cech2 B.r0 B.r1 c) = 0 := by
    rw [map_sub, hc, ← LinearMap.comp_apply G.π1, G.hπ, LinearMap.comp_apply, sub_self]
  obtain ⟨w, hw⟩ := (G.ex1 _).mp h1
  obtain ⟨y, c', hyc⟩ := hf w
  refine ⟨y, G.ι0 c' - c, ?_⟩
  have := congrArg G.ι1 hyc
  rw [map_sub, ← LinearMap.comp_apply G.ι1 (cech2 _ _), G.hι, LinearMap.comp_apply, hw] at this
  rw [map_sub, LinearMap.comp_apply]
  rw [sub_eq_iff_eq_add] at this
  rw [this]; abel

include hf in
/-- **The models with window `f` form a short exact sequence** `0 → P'_f → P_{ι f} → V → 0`. -/
theorem m_sesW : ShortExact (G.mInclW f) (G.mProjW f) where
  inj x y h := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [mInclW, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, Submodule.subtype_apply, Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (G.inj0 h'.2)
  exact := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨y, c⟩, hc⟩ := x
      have h0 : G.π0 c = 0 := congrArg Subtype.val hx
      obtain ⟨c', rfl⟩ := (G.ex0 c).mp h0
      refine ⟨⟨(y, c'), ?_⟩, rfl⟩
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at hc ⊢
      apply G.inj1
      rw [map_sub, map_zero, ← LinearMap.comp_apply G.ι1 (cech2 _ _), G.hι, LinearMap.comp_apply]
      exact hc
    · rintro ⟨x', rfl⟩
      apply Subtype.ext
      show G.π0 (G.ι0 x'.1.2) = 0
      exact (G.ex0 _).mpr ⟨_, rfl⟩
  surj v := by
    obtain ⟨c, hc⟩ := G.surj0 v.1
    have h1 : G.π1 (cech2 B.r0 B.r1 c) = 0 := by
      rw [← LinearMap.comp_apply G.π1, G.hπ, LinearMap.comp_apply, hc]; exact v.2
    obtain ⟨w, hw⟩ := (G.ex1 _).mp h1
    obtain ⟨y, c', hyc⟩ := hf w
    refine ⟨⟨(y, c + G.ι0 c'), ?_⟩, ?_⟩
    · simp only [fpP0, LinearMap.mem_ker, coneOut_apply, map_add, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (cech2 B.r0 B.r1) G.ι0, ← G.hι, LinearMap.comp_apply, ← hw, hyc,
        map_sub]
      abel
    · apply Subtype.ext
      show G.π0 (c + G.ι0 c') = v.1
      rw [map_add, hc, (G.ex0 _).mpr ⟨_, rfl⟩, add_zero]

end GDiv


section ModelSymm

variable {R : Type u} [CommRing R] [Nontrivial R] {P0 P1 Q0 Q1 C0 C1 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {_ : Module.Finite R P0} {_ : Module.Projective R P0} {_ : Module.Finite R P1}
  {_ : Module.Projective R P1} {_ : Module.Finite R Q0} {_ : Module.Projective R Q0}
  {_ : Module.Finite R Q1} {_ : Module.Projective R Q1}
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1}
  {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1} {p0 p1 q0 q1 : ℕ}

lemma modelIso_symm_apply (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (x : detCx (R := R) Q0 Q1 q0 q1) :
    (modelIso hu hv hP0 hP1 hQ0 hQ1).symm x = modelIso hv hu hQ0 hQ1 hP0 hP1 x := by
  rw [LinearEquiv.symm_apply_eq, modelIso_trans, modelIso_self]

end ModelSymm

namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

lemma hasRank_punit : HasRank (R := R) PUnit.{u + 1} 0 := fun p => by
  rw [rankAtStalk_eq_zero_of_subsingleton]; rfl

/-- **The divisor step computed with an arbitrary window `f` for `B'`.** `GDiv.step` is the case
of `B'`'s own window (`step_eq_stepW`). -/
def stepW {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) :
    B.lam ≃ₗ[R] B'.lam ⊗[R] ⋀[R]^v G.V :=
  haveI := (G.m_sesW f hf).finite
  haveI := (G.m_sesW f hf).projective
  (modelIso B.model (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) ((G.m_sesW f hf).hasRank hr hV)
      (by simpa using (hasRank_of_basis (Pi.basisFun R (Fin k)) : HasRank (R := R) (Fin k → R) k))).trans
    ((detSES (G.m_sesW f hf) (ses1 (n := k)) hr hV (hasRank_of_basis (Pi.basisFun R _))
        (hasRank_punit (R := R))).symm.trans
      (TensorProduct.congr (modelIso (fp_isQIso _ _ hf) B'.model hr
        (hasRank_of_basis (Pi.basisFun R _)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))) detConc0))

set_option maxHeartbeats 4000000 in
/-- The inverse of `stepW` on pure tensors. -/
theorem stepW_symm_tmul {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) (φ : B'.lam) (ν : ⋀[R]^v G.V) :
    haveI := (G.m_sesW f hf).finite
    haveI := (G.m_sesW f hf).projective
    (G.stepW hV f hf hr).symm (φ ⊗ₜ ν) =
      modelIso (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf)) B.model
        ((G.m_sesW f hf).hasRank hr hV)
        (by simpa using (hasRank_of_basis (Pi.basisFun R (Fin k)) : HasRank (R := R) (Fin k → R) k))
        B.hP0 (hasRank_of_basis (Pi.basisFun R _))
        (detSES (G.m_sesW f hf) (ses1 (n := k)) hr hV (hasRank_of_basis (Pi.basisFun R _))
          (hasRank_punit (R := R))
          (modelIso B'.model (fp_isQIso _ _ hf) B'.hP0 (hasRank_of_basis (Pi.basisFun R _)) hr
            (hasRank_of_basis (Pi.basisFun R _)) φ ⊗ₜ detConc0.symm ν)) := by
  simp only [stepW, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.congr_symm_tmul, LinearEquiv.symm_symm]
  erw [modelIso_symm_apply, modelIso_symm_apply]

theorem step_eq_stepW :
    haveI : Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Finite.equiv (fpEquiv B'.model)
    haveI : Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) :=
      Module.Projective.of_equiv (fpEquiv B'.model)
    G.step hV = G.stepW hV B'.u1 (fun z => by
        obtain ⟨⟨y, c⟩, hyc⟩ := B'.model.surj z
        exact ⟨y, c, hyc.symm⟩) (HasRank.of_equiv (fpEquiv B'.model) B'.hP0) := rfl

end GDiv


/-! ### Extending a window -/

section WinExt

variable {R : Type u} [CommRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] (dC : C0 →ₗ[R] C1) {k k2 l : ℕ}
  {f : (Fin k → R) →ₗ[R] C1} {f2 : (Fin k2 → R) →ₗ[R] C1}
  {e : (Fin k → R) →ₗ[R] (Fin k2 → R)} {p : (Fin k2 → R) →ₗ[R] (Fin l → R)}
  (hfe : f2 ∘ₗ e = f)

/-- The window inclusion `fp(f) → fp(f₂)` for `f = f₂ ∘ e`. -/
def jFp : fpP0 dC f →ₗ[R] fpP0 dC f2 :=
  LinearMap.codRestrict _ (LinearMap.prodMap e LinearMap.id ∘ₗ (fpP0 dC f).subtype) (fun x => by
    have h := x.2
    simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h ⊢
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, Submodule.subtype_apply,
      LinearMap.id_apply]
    rw [← LinearMap.comp_apply f2, hfe, h])

/-- The cokernel `fp(f₂) → Rˡ` of the window inclusion. -/
def pFp (p : (Fin k2 → R) →ₗ[R] (Fin l → R)) : fpP0 dC f2 →ₗ[R] (Fin l → R) :=
  p ∘ₗ LinearMap.fst R _ _ ∘ₗ (fpP0 dC f2).subtype

include hfe in
theorem ses_jFp (hep : ShortExact e p) (hf : ∀ z, ∃ y c, z = f y - dC c) :
    ShortExact (jFp dC hfe) (pFp dC p) where
  inj x y h := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [jFp, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      Submodule.subtype_apply, LinearMap.id_apply, Prod.mk.injEq] at h'
    exact Prod.ext (hep.inj h'.1) h'.2
  exact := by
    rintro ⟨⟨y, m⟩, hx⟩
    constructor
    · intro h0
      obtain ⟨y', rfl⟩ := (hep.exact y).mp h0
      refine ⟨⟨(y', m), ?_⟩, rfl⟩
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at hx ⊢
      rw [← hfe, LinearMap.comp_apply, hx]
    · rintro ⟨x', hx'⟩
      have := congrArg (fun x => (Subtype.val x).1) hx'
      simp only [jFp, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
        Submodule.subtype_apply] at this
      show p y = 0
      rw [← this]; exact (hep.exact _).mpr ⟨_, rfl⟩
  surj z := by
    obtain ⟨y2, hy2⟩ := hep.surj z
    obtain ⟨y', c, hc⟩ := hf (f2 y2)
    refine ⟨⟨(y2 - e y', -c), ?_⟩, ?_⟩
    · simp only [fpP0, LinearMap.mem_ker, coneOut_apply, map_sub, map_neg]
      rw [← LinearMap.comp_apply f2 e, hfe, hc]; abel
    · show p (y2 - e y') = z
      rw [map_sub, hy2, (hep.exact _).mpr ⟨_, rfl⟩, sub_zero]

include hfe in
lemma isLift_jFp : IsLift (fpD dC f) (fpD dC f2) dC (fpU0 dC f) f (fpU0 dC f2) f2 (jFp dC hfe) e where
  comm := rfl
  htpy := ⟨0, by rw [LinearMap.zero_comp, add_zero]; rfl,
    by rw [LinearMap.comp_zero, add_zero, hfe]⟩

end WinExt




namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

set_option maxHeartbeats 16000000 in
/-- **Extending the window by `l` columns changes the divisor step by `(−1)^{lv}`**
(`v = rank V`). So `GDiv.step` depends on the model of `B'` through this sign, and
`(−1)^{v n} step` (`n` = window size) is model-independent (`stepN`). -/
theorem stepW_extend {k l : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (f2 : (Fin (k + l) → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)
    (hf2 : ∀ z, ∃ y c, z = f2 y - cech2 B'.r0 B'.r1 c)
    {e : (Fin k → R) →ₗ[R] (Fin (k + l) → R)} {p : (Fin (k + l) → R) →ₗ[R] (Fin l → R)}
    (hep : ShortExact e p) (hfe : f2 ∘ₗ e = f) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) (x : B.lam) :
    haveI := (ses_jFp _ hfe hep hf).finite
    haveI := (ses_jFp _ hfe hep hf).projective
    G.stepW hV f2 hf2 ((ses_jFp _ hfe hep hf).hasRank hr
        (hasRank_of_basis (Pi.basisFun R (Fin l)))) x =
      (-1 : R) ^ (l * v) • G.stepW hV f hf hr x := by
  have AB0 := ses_jFp (cech2 B'.r0 B'.r1) hfe hep hf
  haveI := AB0.finite
  haveI := AB0.projective
  have hfe' : (G.ι1 ∘ₗ f2) ∘ₗ e = G.ι1 ∘ₗ f := by rw [LinearMap.comp_assoc, hfe]
  have CD0 := ses_jFp (cech2 B.r0 B.r1) hfe' hep (G.hfW f hf)
  have AC0 := G.m_sesW f hf
  have BD0 := G.m_sesW f2 hf2
  haveI := AC0.finite
  haveI := AC0.projective
  haveI := BD0.finite
  haveI := BD0.projective
  have hk : HasRank (R := R) (Fin k → R) k := hasRank_of_basis (Pi.basisFun R _)
  have hl : HasRank (R := R) (Fin l → R) l := hasRank_of_basis (Pi.basisFun R _)
  have hkl : HasRank (R := R) (Fin (k + l) → R) (k + l) := hasRank_of_basis (Pi.basisFun R _)
  have h0 := hasRank_punit (R := R)
  set c : R := (-1 : R) ^ (l * v)
  have hc : c * c = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set S1 := G.stepW hV f hf hr
  set S2 := G.stepW hV f2 hf2 (AB0.hasRank hr hl)
  suffices hsymm : ∀ y, S2.symm y = c • S1.symm y by
    have h1 := hsymm (S1 x)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq] at h1
    rw [h1, map_smul, smul_smul, hc, one_smul]
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]
  | tmul φ ν =>
    rw [stepW_symm_tmul, stepW_symm_tmul]
    -- the window inclusion on `C(B')`
    rw [← modelIso_trans B'.model (fp_isQIso _ _ hf) (fp_isQIso _ _ hf2) B'.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hk (AB0.hasRank hr hl) hkl,
      modelIso_eq _ _ (isLift_jFp (cech2 B'.r0 B'.r1) hfe),
      detQ_acyclic' AB0 hep (LinearEquiv.refl R _) rfl rfl hr hk hl hl _ _ _ rfl rfl, detSES'_rfl]
    -- the window inclusion on `C(B)`
    rw [← modelIso_trans (fp_isQIso _ _ (G.hfW f hf)) (fp_isQIso _ _ (G.hfW f2 hf2)) B.model
      (AC0.hasRank hr hV) (by simpa using hk) (BD0.hasRank (AB0.hasRank hr hl) hV)
      (by simpa using hkl) B.hP0 (hasRank_of_basis (Pi.basisFun R _)),
      modelIso_eq _ _ (isLift_jFp (cech2 B.r0 B.r1) hfe'),
      detQ_acyclic' CD0 hep (LinearEquiv.refl R _) rfl rfl (AC0.hasRank hr hV) (by simpa using hk)
        hl hl _ _ _ (by omega) (by omega)]
    refine Eq.trans (congrArg _ ?_) (LinearEquiv.map_smul _ c _)
    have := detSES_twoFilt AB0 hep AC0 (ses1 (n := k)) BD0 (ses1 (n := k + l)) CD0 hep
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      hr hk hl hl hV h0 rfl rfl (by omega) (by omega)
      (modelIso B'.model (fp_isQIso _ _ hf) B'.hP0 (hasRank_of_basis (Pi.basisFun R _)) hr hk φ)
      (map l (LinearEquiv.refl R (Fin l → R)).symm.toLinearMap) (detConc0.symm ν)
    rw [detSES'_rfl] at this
    rw [this]
    simp [c]

include hV in
/-- `stepW_extend` for a window of any size `k₂ = k + l`. -/
theorem stepW_extend' {k k2 l : ℕ} (hk2 : k + l = k2) (f : (Fin k → R) →ₗ[R] B'.M01)
    (f2 : (Fin k2 → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)
    (hf2 : ∀ z, ∃ y c, z = f2 y - cech2 B'.r0 B'.r1 c)
    {e : (Fin k → R) →ₗ[R] (Fin k2 → R)} {p : (Fin k2 → R) →ₗ[R] (Fin l → R)}
    (hep : ShortExact e p) (hfe : f2 ∘ₗ e = f) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) (x : B.lam) :
    haveI := (ses_jFp _ hfe hep hf).finite
    haveI := (ses_jFp _ hfe hep hf).projective
    G.stepW hV f2 hf2 ((ses_jFp _ hfe hep hf).hasRank hr
        (hasRank_of_basis (Pi.basisFun R (Fin l)))) x =
      (-1 : R) ^ (l * v) • G.stepW hV f hf hr x := by
  subst hk2
  exact G.stepW_extend hV f f2 hf hf2 hep hfe hr x

end GDiv

/-! ### Concatenating windows -/

section Concat

variable {R : Type u} [CommRing R]

/-- `Rᵏ × Rᵏ' ≅ Rᵏ⁺ᵏ'`. -/
def appL (k k' : ℕ) : ((Fin k → R) × (Fin k' → R)) ≃ₗ[R] (Fin (k + k') → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k') R R).symm.trans
    (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)

lemma ses_appL_inl (k k' : ℕ) :
    ShortExact ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inl R _ _)
      (LinearMap.snd R _ _ ∘ₗ (appL (R := R) k k').symm.toLinearMap) where
  inj := (appL k k').injective.comp LinearMap.inl_injective
  exact y := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (appL (R := R) k k').surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
    constructor
    · rintro rfl; exact ⟨a, rfl⟩
    · rintro ⟨a', h⟩; have := (appL (R := R) k k').injective h; simp at this; exact this.2.symm
  surj b := ⟨appL k k' (0, b), by simp⟩

lemma ses_appL_inr (k k' : ℕ) :
    ShortExact ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inr R _ _)
      (LinearMap.fst R _ _ ∘ₗ (appL (R := R) k k').symm.toLinearMap) where
  inj := (appL k k').injective.comp LinearMap.inr_injective
  exact y := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (appL (R := R) k k').surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.fst_apply, Set.mem_range, LinearMap.inr_apply]
    constructor
    · rintro rfl; exact ⟨b, rfl⟩
    · rintro ⟨b', h⟩; have := (appL (R := R) k k').injective h; simp at this; exact this.1.symm
  surj a := ⟨appL k k' (a, 0), by simp⟩

end Concat

namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

/-- `stepW` does not depend on the rank numeral. -/
theorem stepW_congr_rank {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r r' : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r)
    (hr' : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r') (x : B.lam) :
    G.stepW hV f hf hr x = G.stepW hV f hf hr' x := by
  obtain rfl := HasRank.unique hr hr'
  rfl

set_option maxHeartbeats 4000000 in
/-- **Window independence of the normalized step**: for any two windows `f`, `g` of sizes `k`,
`k'`, `(−1)^{kv} stepW f = (−1)^{k'v} stepW g`. -/
theorem stepW_indep {k k' : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01) (g : (Fin k' → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)
    (hg : ∀ z, ∃ y c, z = g y - cech2 B'.r0 B'.r1 c) {r r' : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) g)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) g)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r)
    (hr' : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) g) r') (x : B.lam) :
    (-1 : R) ^ (k * v) • G.stepW hV f hf hr x = (-1 : R) ^ (k' * v) • G.stepW hV g hg hr' x := by
  set W : (Fin (k + k') → R) →ₗ[R] B'.M01 :=
    LinearMap.coprod f g ∘ₗ (appL (R := R) k k').symm.toLinearMap
  have hWf : W ∘ₗ ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inl R _ _) = f := by
    ext y; simp [W]
  have hWg : W ∘ₗ ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inr R _ _) = g := by
    ext y; simp [W]
  have hW : ∀ z, ∃ y c, z = W y - cech2 B'.r0 B'.r1 c := fun z => by
    obtain ⟨y, c, h⟩ := hf z
    exact ⟨_, c, by rw [← hWf] at h; exact h⟩
  have h1 := G.stepW_extend' hV rfl f W hf hW (ses_appL_inl k k') hWf hr x
  have h2 := G.stepW_extend' hV (Nat.add_comm k' k) g W hg hW (ses_appL_inr k k') hWg hr' x
  have hrr : r + k' = r' + k := by
    haveI := (ses_jFp _ hWf (ses_appL_inl k k') hf).finite
    exact HasRank.unique ((ses_jFp _ hWf (ses_appL_inl k k') hf).hasRank hr
      (hasRank_of_basis (Pi.basisFun R (Fin k'))))
      ((ses_jFp _ hWg (ses_appL_inr k k') hg).hasRank hr'
      (hasRank_of_basis (Pi.basisFun R (Fin k))))
  haveI := (ses_jFp _ hWf (ses_appL_inl k k') hf).finite
  haveI := (ses_jFp _ hWf (ses_appL_inl k k') hf).projective
  rw [G.stepW_congr_rank hV W hW _ ((ses_jFp _ hWf (ses_appL_inl k k') hf).hasRank hr
    (hasRank_of_basis (Pi.basisFun R (Fin k'))))] at h2
  rw [h2] at h1
  have hs : ∀ m : ℕ, (-1 : R) ^ m * (-1 : R) ^ m = 1 := fun m => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ (k * v) • G.stepW hV f hf hr x
      = (-1 : R) ^ (k * v) • ((-1 : R) ^ (k' * v) • ((-1 : R) ^ (k' * v) •
          G.stepW hV f hf hr x)) := by rw [smul_smul ((-1 : R) ^ (k' * v)), hs, one_smul]
    _ = (-1 : R) ^ (k * v) • ((-1 : R) ^ (k' * v) • ((-1 : R) ^ (k * v) •
          G.stepW hV g hg hr' x)) := by rw [← h1]
    _ = (-1 : R) ^ (k' * v) • G.stepW hV g hg hr' x := by
      rw [smul_comm ((-1 : R) ^ (k' * v)), smul_smul, hs, one_smul]

/-- **The normalized (model-independent) divisor step** `(−1)^{v n} step`, where `n` is the
window size of `B'`'s model and `v = rank V`. -/
def stepN : B.lam ≃ₗ[R] B'.lam ⊗[R] ⋀[R]^v G.V :=
  G.step hV ≪≫ₗ LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (B'.n * v))

lemma stepN_apply (x : B.lam) : G.stepN hV x = (-1 : R) ^ (B'.n * v) • G.step hV x := by
  change ((-1 : Rˣ) ^ (B'.n * v)) • G.step hV x = _
  rw [Units.smul_def]; simp

/-- **`stepN` computed with any window**: `stepN = (−1)^{kv} stepW f` for every spanning window
`f` of size `k` (with a finite projective fibre-product model). -/
theorem stepN_eq_stepW {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) (x : B.lam) :
    G.stepN hV x = (-1 : R) ^ (k * v) • G.stepW hV f hf hr x := by
  haveI : Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Finite.equiv (fpEquiv B'.model)
  haveI : Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) :=
    Module.Projective.of_equiv (fpEquiv B'.model)
  rw [stepN_apply, G.step_eq_stepW hV]
  exact (G.stepW_indep hV f B'.u1 hf _ hr _ x).symm

end GDiv

end ArithCoh.Deligne
