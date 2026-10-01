module

public import RequestProject.NumberField.P1Duality
public import RequestProject.SheafCohomology.P1SheafRound3BTests

/-!
# Round 4B tests

1. `Dinv ℚ ≃ ℤ` (`dinvRatIntEquiv`), via the `𝓞 ℚ`-linear `dinvRatEquiv : Dinv ℚ ≃ₗ 𝓞 ℚ`.
2. Projectivity (and freeness) of `Dinv ℚ`.
3. (N4) for `M = 𝓞 K`.
4. (N4) for `M = 𝓞 K²`.
5. ℙ¹/𝓞_K duality for `n = 0`.
6. ℙ¹/𝓞_K duality for `n = -2`.
7. ℙ¹/𝓞_K duality for `n = 2` and `n = -4`, and the `O(2) × O(-4)` residue Gram matrix over `𝓞 K`.
8. The degree-one residue + trace formula (N7), instantiated at `n = 2`.
9. The previous generic-ring tests are imported and re-checked.
10. No generator of the codifferent is used in the general number-field theorem: the only
    generator in this project appears in the `K = ℚ` test below (`dinvRatGen`).

For `K = ℚ` we also show that (N6) reduces to the untwisted duality
`ContChar(H^i_ar(ℙ¹_{𝓞 ℚ}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 ℚ}, O(-n-2))`, the shape of the Round-3B
`ℤ`-based theorem (where `Dinv ℤ ℤ ≅ ℤ`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
  ArithCoh ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.P1Cech ArithCoh.P1Geom ArithCoh.NF

namespace ArithCoh.NFTests

/-! ### 1–2. `K = ℚ`: `Dinv ℚ ≃ ℤ` and projectivity -/

/-- The generator `b ↦ b` of `Dinv ℚ = Hom_ℤ(𝓞 ℚ, ℤ)` (through `𝓞 ℚ ≃ ℤ`); used only in this
`K = ℚ` test. -/
def dinvRatGen : Dinv ℤ (𝓞 ℚ) :=
  Dinv.of Rat.ringOfIntegersEquiv.toAddMonoidHom.toIntLinearMap

@[simp] lemma dinvRatGen_apply (b : 𝓞 ℚ) : dinvRatGen b = Rat.ringOfIntegersEquiv b := rfl

/-- Every `φ ∈ Dinv ℚ` is determined by `φ 1`: `φ b = b · φ(1)`. -/
lemma dinvRat_apply_eq (φ : Dinv ℤ (𝓞 ℚ)) (b : 𝓞 ℚ) :
    φ b = Rat.ringOfIntegersEquiv b * φ 1 := by
  have hb : b = (Rat.ringOfIntegersEquiv b) • (1 : 𝓞 ℚ) := by
    rw [zsmul_one, ← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id,
      RingEquiv.symm_apply_apply]
  conv_lhs => rw [hb]
  rw [Dinv.map_sSmul, smul_eq_mul]

lemma dinvRatGen_bijective :
    Function.Bijective (LinearMap.toSpanSingleton (𝓞 ℚ) (Dinv ℤ (𝓞 ℚ)) dinvRatGen) := by
  constructor
  · intro a b hab
    have := congrArg (fun φ : Dinv ℤ (𝓞 ℚ) => φ 1) hab
    simpa [LinearMap.toSpanSingleton_apply] using this
  · intro φ
    refine ⟨Rat.ringOfIntegersEquiv.symm (φ 1), Dinv.ext fun b => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, Dinv.smul_apply, dinvRatGen_apply, map_mul,
      RingEquiv.apply_symm_apply, dinvRat_apply_eq φ b, mul_comm]

/-- **Test 1.** `Dinv ℚ ≃ₗ[𝓞 ℚ] 𝓞 ℚ`. -/
def dinvRatEquiv : Dinv ℤ (𝓞 ℚ) ≃ₗ[𝓞 ℚ] 𝓞 ℚ :=
  (LinearEquiv.ofBijective _ dinvRatGen_bijective).symm

/-- **Test 1.** `Dinv ℚ ≃+ ℤ`. -/
def dinvRatIntEquiv : Dinv ℤ (𝓞 ℚ) ≃+ ℤ :=
  dinvRatEquiv.toAddEquiv.trans Rat.ringOfIntegersEquiv.toAddEquiv

/-- `Dinv ℚ ≃ ℤ` is evaluation at `1`. -/
theorem dinvRatIntEquiv_apply (φ : Dinv ℤ (𝓞 ℚ)) : dinvRatIntEquiv φ = φ 1 := by
  have h : φ = (Rat.ringOfIntegersEquiv.symm (φ 1)) • dinvRatGen := by
    ext b
    rw [Dinv.smul_apply, dinvRatGen_apply, map_mul, RingEquiv.apply_symm_apply,
      dinvRat_apply_eq φ b, mul_comm]
  have h2 : dinvRatEquiv φ = Rat.ringOfIntegersEquiv.symm (φ 1) := by
    rw [dinvRatEquiv, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply]
    exact h
  simp [dinvRatIntEquiv, h2]

/-- **Test 2.** `Dinv ℚ` is projective (general theorem, no generator). -/
example : Module.Projective (𝓞 ℚ) (Dinv ℤ (𝓞 ℚ)) := inferInstance

/-- **Test 2.** `Dinv ℚ` is free of rank one over `𝓞 ℚ`. -/
example : Module.Free (𝓞 ℚ) (Dinv ℤ (𝓞 ℚ)) := Module.Free.of_equiv dinvRatEquiv.symm

example : Module.finrank (𝓞 ℚ) (Dinv ℤ (𝓞 ℚ)) = 1 := by
  rw [dinvRatEquiv.finrank_eq, Module.finrank_self]

/-! ### 3–4. (N4) -/

/-- **Test 3.** (N4) for `M = 𝓞 K`. -/
example (K : Type) [Field K] [NumberField K] :
    (𝓞 K →ₗ[𝓞 K] DinvK K) ≃ₗ[ℤ] (𝓞 K →ₗ[ℤ] ℤ) :=
  numberField_codifferentDualEquiv

/-- **Test 3, regression.** For `M = 𝓞 K` the trace-dual route and the Round-1 route agree. -/
example (K : Type) [Field K] [NumberField K] (f : 𝓞 K →ₗ[𝓞 K] codiffSub K) :
    numberField_codifferentDualEquiv ((codifferentEquivZDual K).toLinearMap ∘ₗ f) =
      traceDualToZDual f :=
  traceDualEquiv_eq_round1 f

/-- **Test 4.** (N4) for `M = 𝓞 K²`. -/
example (K : Type) [Field K] [NumberField K] :
    ((Fin 2 → 𝓞 K) →ₗ[𝓞 K] DinvK K) ≃ₗ[ℤ] ((Fin 2 → 𝓞 K) →ₗ[ℤ] ℤ) :=
  numberField_codifferentDualEquiv

/-! ### 5–7. ℙ¹/𝓞_K duality -/

section P1

variable (K : Type) [Field K] [NumberField K]

/-- **Test 5.** `n = 0`. -/
example : letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H0ar (𝓞 K) 0) ≃+ (twistDinvOKAb K (-0 - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar (𝓞 K) 0) ≃+ (twistDinvOKAb K (-0 - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar (𝓞 K) 0) ≃+ (twistDinvOKAb K (-0 - 2)).H' 0 ⊤) :=
  p1_numberField_arithmetic_duality K 0

/-- **Test 6.** `n = -2`. -/
example : letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H0ar (𝓞 K) (-2)) ≃+ (twistDinvOKAb K (-(-2) - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar (𝓞 K) (-2)) ≃+ (twistDinvOKAb K (-(-2) - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar (𝓞 K) (-2)) ≃+ (twistDinvOKAb K (-(-2) - 2)).H' 0 ⊤) :=
  p1_numberField_arithmetic_duality K (-2)

/-- **Test 7.** `n = 2` (dual sheaf `O(-4) ⊗ d_K⁻¹`). -/
example : letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H1ar (𝓞 K) 2) ≃+ (twistDinvOKAb K (-2 - 2)).H' 1 ⊤) :=
  (p1_numberField_arithmetic_duality K 2).2.1

/-- **Test 7.** `n = -4` (dual sheaf `O(2) ⊗ d_K⁻¹`). -/
example : letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H2ar (𝓞 K) (-4)) ≃+ (twistDinvOKAb K (-(-4) - 2)).H' 0 ⊤) :=
  (p1_numberField_arithmetic_duality K (-4)).2.2

/-- **Test 7.** The residue Gram matrix of `H⁰(ℙ¹_{𝓞 K}, O(2)) × H¹(ℙ¹_{𝓞 K}, O(-4))` is the
identity. -/
example :
    (Matrix.of fun i j : Fin 3 =>
        sheafSerrePairing (𝓞 K) 2 (sheafH0Basis (𝓞 K) 2 (Fin.cast (by decide) i))
          (sheafH1Basis (𝓞 K) (-2 - 2) (Fin.cast (by decide) j))) =
      !![1, 0, 0; 0, 1, 0; 0, 0, 1] :=
  ArithCoh.P1Round3BTests.sheaf_gram_O2_Ominus4 (𝓞 K)

/-! ### 8. (N7) -/

/-- **Test 8.** The degree-one pairing for `n = 2` is residue followed by the trace functional
of the codifferent element `x`. -/
example (η : (twistAb (𝓞 K) (-2 - 2)).H' 1 ⊤) (x : codiffSub K) (z : Z1cmp (p1D (𝓞 K) 2))
    (c : P1Cech.Pn0 (𝓞 K) 2) :
    letI : TopologicalSpace (𝓞 K) := ⊥
    (p1NFDuality_h1 K 2).symm
        (H'map ((SheafOfModules.toSheaf _).map
          (tensorWith (𝓞 K) (Dinv ℤ (𝓞 K)) (-2 - 2) (codifferentEquivZDual K x))) 1 ⊤ η)
        (Submodule.Quotient.mk z) =
      ((realExt (traceResidueFunctional 2 η x) z.1.2 : ℝ) : AddCircle (1 : ℝ)) ∧
    (traceResidueFunctional 2 η x c : ℚ) =
      Algebra.trace ℚ K ((x : K) *
        (sheafSerrePairing (𝓞 K) 2 ((sheafH0_coeff (𝓞 K) 2).symm c) η : 𝓞 K)) :=
  letI : TopologicalSpace (𝓞 K) := ⊥
  ⟨p1NFDuality_h1_symm_codifferent 2 η x z, traceResidueFunctional_apply 2 η x c⟩

end P1

/-! ### `K = ℚ`: reduction to the untwisted theorem -/

/-- For `K = ℚ`, `H^j(ℙ¹_{𝓞 ℚ}, O(m) ⊗ d_ℚ⁻¹) ≃ₗ[𝓞 ℚ] H^j(ℙ¹_{𝓞 ℚ}, O(m))`. -/
def sheafH_DinvRat_linearEquiv (j : ℕ) (m : ℤ) :
    (twistDinvOKAb ℚ m).H' j ⊤ ≃ₗ[𝓞 ℚ] (twistAb (𝓞 ℚ) m).H' j ⊤ :=
  (sheafH_DinvOK_linearEquiv ℚ j m).trans
    ((LinearEquiv.lTensor _ dinvRatEquiv).trans (TensorProduct.rid _ _))

/-- **(N6) for `K = ℚ`** reduces to `ContChar(H^i_ar(ℙ¹_{𝓞 ℚ}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 ℚ}, O(-n-2))`,
the shape of the Round-3B `ℤ`-based theorem (`Dinv` trivialised). -/
theorem p1_rat_arithmetic_duality (n : ℤ) :
    letI : TopologicalSpace (𝓞 ℚ) := ⊥
    Nonempty (ContChar (H0ar (𝓞 ℚ) n) ≃+ (twistAb (𝓞 ℚ) (-n - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar (𝓞 ℚ) n) ≃+ (twistAb (𝓞 ℚ) (-n - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar (𝓞 ℚ) n) ≃+ (twistAb (𝓞 ℚ) (-n - 2)).H' 0 ⊤) :=
  letI : TopologicalSpace (𝓞 ℚ) := ⊥
  ⟨⟨(p1NFDuality_h0 ℚ n).trans (sheafH_DinvRat_linearEquiv 2 _).toAddEquiv⟩,
    ⟨(p1NFDuality_h1 ℚ n).trans (sheafH_DinvRat_linearEquiv 1 _).toAddEquiv⟩,
    ⟨(p1NFDuality_h2 ℚ n).trans (sheafH_DinvRat_linearEquiv 0 _).toAddEquiv⟩⟩

end ArithCoh.NFTests
