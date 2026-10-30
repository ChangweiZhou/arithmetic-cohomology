import RequestProject.Deligne.VecBundleSESSign
import RequestProject.Deligne.VecBundleSESNat

/-!
# Associativity of the additivity isomorphism (Deligne 4.3(d), §9 inputs, B7a)

For a filtration `A ⊂ B ⊂ D` of perfect two-term complexes with `C = B/A`, `E = D/B`,
`F = D/A` (so `0 → C → F → E → 0`), the two isomorphisms
`det A ⊗ det C ⊗ det E ≃ det D` agree:

* `detMul_assoc_ea` (one degree, in the exterior algebra): `μ_{AD}(α ⊗ μ_{CF}(γ ⊗ ε)) =
  μ_{BD}(μ_{AB}(α ⊗ γ) ⊗ ε)`, with sections adapted to the filtration;
* **`detSES_assocFilt3`**: `detSES_{BD}(detSES_{AB}(φ_A ⊗ φ_C) ⊗ φ_E) =
  detSES_{AD}(φ_A ⊗ detSES_{CF}(φ_C ⊗ φ_E))` (up to the identification of the degrees
  `(a + c) + e = a + (c + e)`, `castCx`);
* **`detSESK_assoc`**: the same for the Koszul-corrected `detSESK`. The signs agree exactly:
  `(a₀ + c₀)(e₀ + e₁) + a₀(c₀ + c₁) = a₀(c₀ + e₀ + c₁ + e₁) + c₀(e₀ + e₁)`.

General: any nontrivial commutative ring, all ranks.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

section Degree

variable {A B C D E F : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
  [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B]
  [Module.Finite R C] [Module.Projective R C] [Module.Finite R D] [Module.Projective R D]
  [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
  {iA : A →ₗ[R] B} {pC : B →ₗ[R] C} {jB : B →ₗ[R] D} {pBD : D →ₗ[R] E} {iAD : A →ₗ[R] D}
  {pF : D →ₗ[R] F} {iC : C →ₗ[R] F} {pE : F →ₗ[R] E} {a c e : ℕ}

/-- **Associativity of `detMulEquiv`** in one degree, in the exterior algebra. -/
theorem detMul_assoc_ea (hAB : ShortExact iA pC) (hBD : ShortExact jB pBD)
    (hAD : ShortExact iAD pF) (hCF : ShortExact iC pE) (e1 : iAD = jB ∘ₗ iA)
    (e2 : pBD = pE ∘ₗ pF) (e3 : pF ∘ₗ jB = iC ∘ₗ pC)
    (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c) (hE : HasRank (R := R) E e)
    (hB : HasRank (R := R) B (a + c)) (hF : HasRank (R := R) F (c + e))
    (α : ⋀[R]^a A) (γ : ⋀[R]^c C) (ε : ⋀[R]^e E) :
    ((detMulEquiv hAD hA hF (α ⊗ₜ detMulEquiv hCF hC hE (γ ⊗ₜ ε)) : ⋀[R]^(a + (c + e)) D) :
        ExteriorAlgebra R D) =
      ((detMulEquiv hBD hB hE (detMulEquiv hAB hA hC (α ⊗ₜ γ) ⊗ₜ ε) : ⋀[R]^(a + c + e) D) :
        ExteriorAlgebra R D) := by
  set σC := hAB.sec
  set sE := hBD.sec
  have hsE : pE ∘ₗ (pF ∘ₗ sE) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, ← e2]; exact hBD.sec_spec
  set r := retr hCF (pF ∘ₗ sE) hsE
  have hr : ∀ f, iC (r f) = f - pF (sE (pE f)) := retr_spec hCF _ hsE
  set σF := jB ∘ₗ σC ∘ₗ r + sE ∘ₗ pE
  have hσF : pF ∘ₗ σF = LinearMap.id := by
    refine LinearMap.ext fun f => ?_
    have h1 := LinearMap.congr_fun e3 (σC (r f))
    have h2 := LinearMap.congr_fun hAB.sec_spec (r f)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    show pF (jB (σC (r f)) + sE (pE f)) = f
    rw [map_add, h1, h2, hr]
    abel
  have hσFi : σF ∘ₗ iC = jB ∘ₗ σC := by
    refine LinearMap.ext fun x => ?_
    have h0 : pE (iC x) = 0 := hCF.exact.apply_apply_eq_zero x
    have hri : r (iC x) = x := hCF.inj (by rw [hr, h0, map_zero, map_zero, sub_zero])
    simp [σF, hri, h0]
  have hσFs : σF ∘ₗ (pF ∘ₗ sE) = sE := by
    refine LinearMap.ext fun y => ?_
    have h1 : pE (pF (sE y)) = y := LinearMap.congr_fun hsE y
    have hrs : r (pF (sE y)) = 0 := hCF.inj (by rw [hr, h1, sub_self, map_zero])
    simp [σF, hrs, h1]
  rw [detMulEquiv_ea hAD hA hF σF hσF, detMulEquiv_ea hCF hC hE (pF ∘ₗ sE) hsE,
    detMulEquiv_ea hBD hB hE sE hBD.sec_spec, detMulEquiv_ea hAB hA hC σC hAB.sec_spec,
    map_mul, map_mul, ea_map_map, ea_map_map, ea_map_map, ea_map_map, hσFi, hσFs, e1, mul_assoc]

end Degree

section Cx

variable {A0 A1 B0 B1 C0 C1 D0 D1 E0 E1 F0 F1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
  [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
  [AddCommGroup F0] [Module R F0] [AddCommGroup F1] [Module R F1]
  [Module.Finite R A0] [Module.Projective R A0] [Module.Finite R A1] [Module.Projective R A1]
  [Module.Finite R B0] [Module.Projective R B0] [Module.Finite R B1] [Module.Projective R B1]
  [Module.Finite R C0] [Module.Projective R C0] [Module.Finite R C1] [Module.Projective R C1]
  [Module.Finite R D0] [Module.Projective R D0] [Module.Finite R D1] [Module.Projective R D1]
  [Module.Finite R E0] [Module.Projective R E0] [Module.Finite R E1] [Module.Projective R E1]
  [Module.Finite R F0] [Module.Projective R F0] [Module.Finite R F1] [Module.Projective R F1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1} {dD : D0 →ₗ[R] D1}
  {dE : E0 →ₗ[R] E1} {dF : F0 →ₗ[R] F1} {a0 a1 c0 c1 e0 e1 : ℕ}

/-- **A filtration `A ⊂ B ⊂ D`** of two-term complexes, with `C = B/A`, `E = D/B`, `F = D/A`:
the four short exact sequences and their compatibilities in both degrees. -/
structure CxFilt3 (dA : A0 →ₗ[R] A1) (dB : B0 →ₗ[R] B1) (dC : C0 →ₗ[R] C1) (dD : D0 →ₗ[R] D1)
    (dE : E0 →ₗ[R] E1) (dF : F0 →ₗ[R] F1) where
  AB : CxSES dA dB dC
  BD : CxSES dB dD dE
  AD : CxSES dA dD dF
  CF : CxSES dC dF dE
  i0 : AD.i0 = BD.i0 ∘ₗ AB.i0
  i1 : AD.i1 = BD.i1 ∘ₗ AB.i1
  p0 : BD.π0 = CF.π0 ∘ₗ AD.π0
  p1 : BD.π1 = CF.π1 ∘ₗ AD.π1
  c0 : AD.π0 ∘ₗ BD.i0 = CF.i0 ∘ₗ AB.π0
  c1 : AD.π1 ∘ₗ BD.i1 = CF.i1 ∘ₗ AB.π1

/-- The identification of degrees `a + (c + e) = (a + c) + e` on `det D`. -/
def castCx (a0 a1 c0 c1 e0 e1 : ℕ) :
    detCx (R := R) D0 D1 (a0 + (c0 + e0)) (a1 + (c1 + e1)) ≃ₗ[R]
      detCx (R := R) D0 D1 (a0 + c0 + e0) (a1 + c1 + e1) :=
  LinearEquiv.arrowCongr (castExt (Nat.add_assoc a1 c1 e1).symm)
    (castExt (Nat.add_assoc a0 c0 e0).symm)

variable [Nontrivial R]

lemma castExt1_symm_mul (X : CxFilt3 dA dB dC dD dE dF)
    (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
    (hC0 : HasRank (R := R) C0 c0) (hC1 : HasRank (R := R) C1 c1)
    (hE0 : HasRank (R := R) E0 e0) (hE1 : HasRank (R := R) E1 e1)
    (hB0 : HasRank (R := R) B0 (a0 + c0)) (hB1 : HasRank (R := R) B1 (a1 + c1))
    (hF0 : HasRank (R := R) F0 (c0 + e0)) (hF1 : HasRank (R := R) F1 (c1 + e1)) (α : ⋀[R]^a1 A1) (γ' : ⋀[R]^c1 C1)
    (ε : ⋀[R]^e1 E1) :
    (castExt (R := R) (W := D1) (Nat.add_assoc a1 c1 e1).symm).symm
        (detMulEquiv X.BD.h1 hB1 hE1 (detMulEquiv X.AB.h1 hA1 hC1 (α ⊗ₜ γ') ⊗ₜ ε)) =
      detMulEquiv X.AD.h1 hA1 hF1 (α ⊗ₜ detMulEquiv X.CF.h1 hC1 hE1 (γ' ⊗ₜ ε)) := by
  apply (castExt (R := R) (W := D1) (Nat.add_assoc a1 c1 e1).symm).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, castExt_coe]
  exact (detMul_assoc_ea X.AB.h1 X.BD.h1 X.AD.h1 X.CF.h1 X.i1 X.p1 X.c1 hA1 hC1 hE1 hB1
    hF1 α γ' ε).symm

lemma detSES_assoc_elt (X : CxFilt3 dA dB dC dD dE dF)
    (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
    (hC0 : HasRank (R := R) C0 c0) (hC1 : HasRank (R := R) C1 c1)
    (hE0 : HasRank (R := R) E0 e0) (hE1 : HasRank (R := R) E1 e1)
    (hB0 : HasRank (R := R) B0 (a0 + c0)) (hB1 : HasRank (R := R) B1 (a1 + c1))
    (hF0 : HasRank (R := R) F0 (c0 + e0)) (hF1 : HasRank (R := R) F1 (c1 + e1))
    (φa : detCx (R := R) A0 A1 a0 a1) (φc : detCx (R := R) C0 C1 c0 c1)
    (φe : detCx (R := R) E0 E1 e0 e1) (α : ⋀[R]^a1 A1) (γ' : ⋀[R]^c1 C1) (ε : ⋀[R]^e1 E1) :
    detSES X.BD.h0 X.BD.h1 hB0 hE0 hB1 hE1 (detSES X.AB.h0 X.AB.h1 hA0 hC0 hA1 hC1 (φa ⊗ₜ φc) ⊗ₜ φe)
        (detMulEquiv X.BD.h1 hB1 hE1 (detMulEquiv X.AB.h1 hA1 hC1 (α ⊗ₜ γ') ⊗ₜ ε)) =
      castCx a0 a1 c0 c1 e0 e1 (detSES X.AD.h0 X.AD.h1 hA0 hF0 hA1 hF1
        (φa ⊗ₜ detSES X.CF.h0 X.CF.h1 hC0 hE0 hC1 hE1 (φc ⊗ₜ φe)))
        (detMulEquiv X.BD.h1 hB1 hE1 (detMulEquiv X.AB.h1 hA1 hC1 (α ⊗ₜ γ') ⊗ₜ ε)) := by
  rw [detSES_tmul X.BD.h0 X.BD.h1 hB0 hE0 hB1 hE1, detSES_tmul X.AB.h0 X.AB.h1 hA0 hC0 hA1 hC1,
    castCx, LinearEquiv.arrowCongr_apply,
    castExt1_symm_mul X hA0 hA1 hC0 hC1 hE0 hE1 hB0 hB1 hF0 hF1 α γ' ε,
    detSES_tmul X.AD.h0 X.AD.h1 hA0 hF0 hA1 hF1, detSES_tmul X.CF.h0 X.CF.h1 hC0 hE0 hC1 hE1]
  apply Subtype.ext
  rw [castExt_coe]
  exact (detMul_assoc_ea X.AB.h0 X.BD.h0 X.AD.h0 X.CF.h0 X.i0 X.p0 X.c0 hA0 hC0 hE0 hB0 hF0
    _ _ _).symm

/-- **Associativity of `detSES`** along a filtration (Deligne 4.3(d)). -/
theorem detSES_assocFilt3 (X : CxFilt3 dA dB dC dD dE dF)
    (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
    (hC0 : HasRank (R := R) C0 c0) (hC1 : HasRank (R := R) C1 c1)
    (hE0 : HasRank (R := R) E0 e0) (hE1 : HasRank (R := R) E1 e1)
    (hB0 : HasRank (R := R) B0 (a0 + c0)) (hB1 : HasRank (R := R) B1 (a1 + c1))
    (hF0 : HasRank (R := R) F0 (c0 + e0)) (hF1 : HasRank (R := R) F1 (c1 + e1))
    (φa : detCx (R := R) A0 A1 a0 a1) (φc : detCx (R := R) C0 C1 c0 c1)
    (φe : detCx (R := R) E0 E1 e0 e1) :
    detSES X.BD.h0 X.BD.h1 hB0 hE0 hB1 hE1 (detSES X.AB.h0 X.AB.h1 hA0 hC0 hA1 hC1 (φa ⊗ₜ φc) ⊗ₜ φe) =
      castCx a0 a1 c0 c1 e0 e1 (detSES X.AD.h0 X.AD.h1 hA0 hF0 hA1 hF1
        (φa ⊗ₜ detSES X.CF.h0 X.CF.h1 hC0 hE0 hC1 hE1 (φc ⊗ₜ φe))) := by
  refine LinearMap.ext fun γ => ?_
  obtain ⟨t, rfl⟩ := (detMulEquiv X.BD.h1 hB1 hE1).surjective γ
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add t t' ht ht' => rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, ht, ht']
  | tmul y ε =>
    obtain ⟨s, rfl⟩ := (detMulEquiv X.AB.h1 hA1 hC1).surjective y
    induction s using TensorProduct.induction_on with
    | zero => rw [LinearEquiv.map_zero, zero_tmul, LinearEquiv.map_zero, LinearMap.map_zero,
        LinearMap.map_zero]
    | add s s' hs hs' => rw [LinearEquiv.map_add, add_tmul, LinearEquiv.map_add,
        LinearMap.map_add, LinearMap.map_add, hs, hs']
    | tmul α γ' => exact detSES_assoc_elt X hA0 hA1 hC0 hC1 hE0 hE1 hB0 hB1 hF0 hF1 φa φc φe α γ' ε

/-- **Associativity of the Koszul-corrected `detSESK`**: the signs agree exactly. -/
theorem detSESK_assoc (X : CxFilt3 dA dB dC dD dE dF)
    (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
    (hC0 : HasRank (R := R) C0 c0) (hC1 : HasRank (R := R) C1 c1)
    (hE0 : HasRank (R := R) E0 e0) (hE1 : HasRank (R := R) E1 e1)
    (hB0 : HasRank (R := R) B0 (a0 + c0)) (hB1 : HasRank (R := R) B1 (a1 + c1))
    (hF0 : HasRank (R := R) F0 (c0 + e0)) (hF1 : HasRank (R := R) F1 (c1 + e1))
    (φa : detCx (R := R) A0 A1 a0 a1) (φc : detCx (R := R) C0 C1 c0 c1)
    (φe : detCx (R := R) E0 E1 e0 e1) :
    detSESK X.BD hB0 hB1 hE0 hE1 (detSESK X.AB hA0 hA1 hC0 hC1 (φa ⊗ₜ φc) ⊗ₜ φe) =
      castCx a0 a1 c0 c1 e0 e1 (detSESK X.AD hA0 hA1 hF0 hF1
        (φa ⊗ₜ detSESK X.CF hC0 hC1 hE0 hE1 (φc ⊗ₜ φe))) := by
  rw [detSESK_apply, detSESK_apply, detSESK_apply, detSESK_apply, ← smul_tmul', tmul_smul]
  simp only [LinearEquiv.map_smul, smul_smul]
  rw [detSES_assocFilt3 X hA0 hA1 hC0 hC1 hE0 hE1 hB0 hB1 hF0 hF1 φa φc φe, ← pow_add, ← pow_add]
  congr 2
  ring

end Cx

end ArithCoh.Deligne
