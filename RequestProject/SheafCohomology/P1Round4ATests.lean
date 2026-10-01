module

public import RequestProject.SheafCohomology.P1ModelIndependence
public import RequestProject.Arith.QuasiIsoTests

/-!
# Round 4A regression tests: genuine coefficients and model independence (part VIII.B)

6. `M = R`: `P1TwistCoeff R n R ≅ O(n)` and `H^j(O(n) ⊗ R) ≃ H^j(O(n))`.
7. `M = R²`: `H^j(O(n) ⊗ R²) ≃ H^j(O(n))²`; for `n = 1`, `H⁰(O(1) ⊗ R²) ≃ (R²)²`.
8. `M = Dinv`: whenever `Dinv` is free of rank one (e.g. `R = ℤ`), it is projective and (C3)
   applies.
9. `O(-2)` with `Dinv` coefficient: `H¹(ℙ¹_R, O(-2) ⊗ Dinv) ≃ Dinv^{h¹}` with `h¹ = h¹(O(-2))`, and
   `H²(ℙ¹_R, O(-2) ⊗ Dinv) = 0`.
10. The residue/codifferent pairing through the actual coefficient sheaf, for `n = 0`.
11. (M1) The finite model `P_n ⊕ [R --1--> R]` (a contractible summand added) computes the same
    arithmetic cohomology and duality.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TensorProduct ArithCoh.SheafCoh ArithCoh.P1Cech ArithCoh.QuasiIsoTests

namespace ArithCoh.P1Geom.Round4ATests

variable (R : Type u) [CommRing R]

/-! ### 6. `M = R` -/

example (n : ℤ) : P1TwistCoeff R R n ≅ P1Twist R n := P1TwistCoeff_self_iso R n

/-- `H^j(O(n) ⊗ R) ≃ H^j(O(n))`. -/
def coeffSelfCohomology (n : ℤ) (j : ℕ) : (twistCoeffAb R R n).H' j ⊤ ≃+ (twistAb R n).H' j ⊤ :=
  (P1TwistCoeff_sheafH_equiv R R n j).trans (TensorProduct.rid R _).toAddEquiv

/-! ### 7. `M = R²` -/

example (n : ℤ) (j : ℕ) :
    (twistCoeffAb R (Fin 2 → R) n).H' j ⊤ ≃+ (Fin 2 → (twistAb R n).H' j ⊤) :=
  P1TwistCoeff_free_sheafH_equiv R 2 n j

/-- `H⁰(ℙ¹_R, O(1) ⊗ R²) ≃ (R^{h⁰(O(1))})²`, with `h⁰(O(1)) = 2`. -/
def coeffFreeH0 : (twistCoeffAb R (Fin 2 → R) 1).H' 0 ⊤ ≃+ (Fin 2 → Fin (h0rank 1) → R) :=
  (P1TwistCoeff_free_sheafH_equiv R 2 1 0).trans
    (AddEquiv.piCongrRight fun _ => (sheafH0_coeff R 1).toAddEquiv)

theorem h0rank_one : h0rank 1 = 2 := rfl

/-! ### 8. `M = Dinv` -/

/-- If `Dinv` is free of rank one over `R` (e.g. `R = ℤ`, generator `id`), it is projective and
(C3) applies to the actual coefficient sheaf `O(n) ⊗ Dinv`. -/
def dinvCohomologyOfGenerator [Module.Free ℤ R] [Module.Finite ℤ R] (d₀ : Dinv ℤ R)
    (h : Function.Bijective (fun a : R => a • d₀)) (j : ℕ) (n : ℤ) :
    (twistDinvAb R n).H' j ⊤ ≃+ sheafH_Dinv R j n :=
  haveI := dinv_projective_of_generator d₀ h
  sheafH_Dinv_geometric R j n

/-! ### 9. `O(-2)` with `Dinv` coefficient -/

variable [Module.Free ℤ R] [Module.Finite ℤ R] [Module.Projective R (Dinv ℤ R)]

/-- `H¹(ℙ¹_R, O(-2) ⊗ Dinv) ≃ Dinv^{h¹(O(-2))}` (actual coefficient-sheaf cohomology). -/
def dinvH1MinusTwo :
    (twistDinvAb R (-2)).H' 1 ⊤ ≃+ (Fin (h1rank (-2)) → Dinv ℤ R) :=
  (sheafH_Dinv_geometric R 1 (-2)).trans
    ((TensorProduct.congr (sheafH1_coeff R (-2)) (LinearEquiv.refl R (Dinv ℤ R))).trans
      ((TensorProduct.comm R _ _).trans
        (TensorProduct.piScalarRight R R (Dinv ℤ R) (Fin (h1rank (-2)))))).toAddEquiv

theorem h1rank_neg_two : h1rank (-2) = 1 := rfl

example : Subsingleton ((twistDinvAb R (-2)).H' 2 ⊤) := P1TwistDinv_sheafH2_eq_zero R (-2)

/-! ### 10. The residue/codifferent pairing through the coefficient sheaf (`n = 0`) -/

example [TopologicalSpace R] (η : (twistAb R (-0 - 2)).H' 1 ⊤) (d : Dinv ℤ R) (z : Z1cmp (p1D R 0)) :
    (p1ArithDualityCoeff_h1 R 0).symm
        (H'map ((SheafOfModules.toSheaf _).map (tensorWith R (Dinv ℤ R) (-0 - 2) d)) 1 ⊤ η)
        (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((LinearMap.toSpanSingleton R (Dinv ℤ R) d) ∘ₗ (sheafSerrePairing R 0).flip η ∘ₗ
            (sheafH0_coeff R 0).symm.toLinearMap)) z.1.2 : ℝ) : AddCircle (1 : ℝ)) :=
  p1ArithDualityCoeff_h1_symm_tensorWith R 0 η d z

/-! ### 11. (M1) with a contractible summand -/

variable [TopologicalSpace R] [DiscreteTopology R]

omit [Module.Free ℤ R] [Module.Finite ℤ R] [Module.Projective R (Dinv ℤ R)] [TopologicalSpace R]
  [DiscreteTopology R] in
/-- The projection `P_n ⊕ [R --1--> R] → P_n` is a quasi-isomorphism. -/
theorem contractibleProj_isQuasiIso (n : ℤ) :
    IsQuasiIso (contractibleProj (A := R) (p1FinitePerfectModel R n)) :=
  (contractibleSummandEquiv (A := R) (p1FinitePerfectModel R n)).symm.isQuasiIso

/-- (M1) for the model `P_n ⊕ [R --1--> R]`: it computes `H^i_ar(ℙ¹_R, O(n))` and its duality. -/
example (n : ℤ) :=
  p1_arithmeticCohomology_independent_of_model R n
    (contractibleProj (A := R) (p1FinitePerfectModel R n)) (contractibleProj_isQuasiIso R n)

end ArithCoh.P1Geom.Round4ATests
