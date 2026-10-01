module

public import RequestProject.SheafCohomology.P1TwistCoeff

/-!
# Round 4A, parts IV.E and V: the codifferent coefficient sheaf and the upgraded duality

Let `R` be a commutative ring, finite free over `ℤ`, and `Dinv = Hom_ℤ(R, ℤ)` its inverse different.

* `P1TwistDinv R n := P1TwistCoeff R n Dinv`, the actual coefficient sheaf `O(n) ⊗_R Dinv`.
* **(C3)** `sheafH_Dinv_geometric : H^j(ℙ¹_R, O(n) ⊗ Dinv) ≃+ H^j(ℙ¹_R, O(n)) ⊗_R Dinv`, for every
  `j`.  The right-hand side is the Round-3B object `sheafH_Dinv R j n`, which is thereby identified
  with actual sheaf cohomology of an actual coefficient sheaf.
* **(C4)** `p1_arithmetic_serre_duality_coeff`:
  `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}(ℙ¹_R, O(-n-2) ⊗ Dinv)` for `i = 0, 1, 2`.
* `p1ArithDualityCoeff_h1_symm_tensorWith`: in degree 1, the character attached to the genuine
  coefficient class `(· ⊗ d)_* η ∈ H¹(ℙ¹, O(-n-2) ⊗ Dinv)` sends the class of a cone cocycle
  `(q, x)` to `φ_ℝ(x) mod ℤ`, where `φ(c) = d(⟨s_c, η⟩)` (residue pairing followed by the
  codifferent functional `d`).

**Scope.**  The coefficient-sheaf construction needs `Dinv` to be a *projective* `R`-module.  This
holds for rings of integers of number fields (and for every monogenic order), but the general
statement "finitely generated torsion-free modules over a Dedekind domain are projective" is not in
Mathlib, so (C3) and (C4) carry the hypothesis `[Module.Projective R (Dinv ℤ R)]`.  It is
discharged for `R = ℤ` in `P1Round4ATests.lean` (`Dinv` free with generator `id`), and in general
from any generator (`dinv_projective_of_generator`).  Finiteness of `Dinv` over `R` is proved.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TensorProduct
  ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.P1Cech

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-! ### `Dinv` as a coefficient module -/

instance dinv_finite_int [Module.Free ℤ R] [Module.Finite ℤ R] : Module.Finite ℤ (Dinv ℤ R) :=
  inferInstanceAs (Module.Finite ℤ (R →ₗ[ℤ] ℤ))

instance dinv_finite [Module.Free ℤ R] [Module.Finite ℤ R] : Module.Finite R (Dinv ℤ R) :=
  Module.Finite.of_restrictScalars_finite ℤ R _

variable {R} in
/-- If `Dinv` has a generator `d₀` (i.e. `a ↦ a • d₀` is bijective, `Dinv ≅ R`), it is
projective. -/
theorem dinv_projective_of_generator (d₀ : Dinv ℤ R)
    (h : Function.Bijective (fun a : R => a • d₀)) : Module.Projective R (Dinv ℤ R) :=
  Module.Projective.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ d₀) h)

/-- **The codifferent coefficient sheaf** `O(n) ⊗_R Dinv` on `ℙ¹_R`, an actual sheaf of
`𝒪`-modules. -/
abbrev P1TwistDinv (n : ℤ) : (P1Proj R).Modules := P1TwistCoeff R (Dinv ℤ R) n

/-- The abelian sheaf underlying `P1TwistDinv R n`. -/
abbrev twistDinvAb (n : ℤ) : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u} :=
  twistCoeffAb R (Dinv ℤ R) n

variable [Module.Free ℤ R] [Module.Finite ℤ R] [Module.Projective R (Dinv ℤ R)]

/-- **(C3)** `H^j(ℙ¹_R, O(n) ⊗ Dinv) ≃+ H^j(ℙ¹_R, O(n)) ⊗_R Dinv = sheafH_Dinv R j n`, where the
left-hand side is Mathlib's derived-functor cohomology of the actual coefficient sheaf
`P1TwistDinv R n`. -/
def sheafH_Dinv_geometric (j : ℕ) (n : ℤ) : (twistDinvAb R n).H' j ⊤ ≃+ sheafH_Dinv R j n :=
  P1TwistCoeff_sheafH_equiv R (Dinv ℤ R) n j

/-- `H²(ℙ¹_R, O(n) ⊗ Dinv) = 0`. -/
theorem P1TwistDinv_sheafH2_eq_zero (n : ℤ) : Subsingleton ((twistDinvAb R n).H' 2 ⊤) :=
  P1TwistCoeff_sheafH2_eq_zero R (Dinv ℤ R) n

/-- (C3) on the classes `(· ⊗ d)_* η`: they go to `η ⊗ d`. -/
theorem sheafH_Dinv_geometric_tensorWith (j : ℕ) (n : ℤ) (d : Dinv ℤ R)
    (η : (twistAb R n).H' j ⊤) :
    sheafH_Dinv_geometric R j n
      (H'map ((SheafOfModules.toSheaf _).map (tensorWith R (Dinv ℤ R) n d)) j ⊤ η) = η ⊗ₜ d :=
  P1TwistCoeff_sheafH_equiv_tensorWith R (Dinv ℤ R) n j d η

/-! ### (C4) -/

variable [TopologicalSpace R]

/-- **(C4), degree 0.** `ContChar(H⁰_ar(ℙ¹_R, O(n))) ≃+ H²(ℙ¹_R, O(-n-2) ⊗ Dinv)`. -/
def p1ArithDualityCoeff_h0 (n : ℤ) : ContChar (H0ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 2 ⊤ :=
  (p1ArithDuality_h0 R n).trans (sheafH_Dinv_geometric R 2 (-n - 2)).symm

/-- **(C4), degree 1.** `ContChar(H¹_ar(ℙ¹_R, O(n))) ≃+ H¹(ℙ¹_R, O(-n-2) ⊗ Dinv)`. -/
def p1ArithDualityCoeff_h1 (n : ℤ) : ContChar (H1ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 1 ⊤ :=
  (p1ArithDuality_h1 R n).trans (sheafH_Dinv_geometric R 1 (-n - 2)).symm

/-- **(C4), degree 2.** `ContChar(H²_ar(ℙ¹_R, O(n))) ≃+ H⁰(ℙ¹_R, O(-n-2) ⊗ Dinv)`. -/
def p1ArithDualityCoeff_h2 (n : ℤ) : ContChar (H2ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 0 ⊤ :=
  (p1ArithDuality_h2 R n).trans (sheafH_Dinv_geometric R 0 (-n - 2)).symm

/-- **(C4) — the upgraded principal endpoint.** For `R` finite free over `ℤ` with `Dinv`
projective over `R` (e.g. `𝓞_K`), and every `n ∈ ℤ`:

  `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}(ℙ¹_R, P1TwistDinv R (-n-2))`   (`i = 0, 1, 2`),

where the right-hand side is Mathlib's derived-functor cohomology of the actual coefficient sheaf
`O(-n-2) ⊗_R Dinv`. -/
theorem p1_arithmetic_serre_duality_coeff (n : ℤ) :
    Nonempty (ContChar (H0ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar R n) ≃+ (twistDinvAb R (-n - 2)).H' 0 ⊤) :=
  ⟨⟨p1ArithDualityCoeff_h0 R n⟩, ⟨p1ArithDualityCoeff_h1 R n⟩, ⟨p1ArithDualityCoeff_h2 R n⟩⟩

/-- **(C4) in degree 1 is residue pairing + codifferent functional, on the genuine coefficient
sheaf.**  For `η ∈ H¹(ℙ¹_R, O(-n-2))` and `d ∈ Dinv`, the class `(· ⊗ d)_* η` of the actual
coefficient sheaf `O(-n-2) ⊗ Dinv` corresponds to the character of `H¹_ar(ℙ¹_R, O(n))` sending the
class of a cone cocycle `(q, x)` to `φ_ℝ(x) mod ℤ`, where `φ(c) = d(⟨s_c, η⟩)`, `s_c` the global
section of `O(n)` with coefficient vector `c` and `⟨·,·⟩` the residue pairing on sheaf cohomology. -/
theorem p1ArithDualityCoeff_h1_symm_tensorWith (n : ℤ) (η : (twistAb R (-n - 2)).H' 1 ⊤)
    (d : Dinv ℤ R) (z : Z1cmp (p1D R n)) :
    (p1ArithDualityCoeff_h1 R n).symm
        (H'map ((SheafOfModules.toSheaf _).map (tensorWith R (Dinv ℤ R) (-n - 2) d)) 1 ⊤ η)
        (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((LinearMap.toSpanSingleton R (Dinv ℤ R) d) ∘ₗ (sheafSerrePairing R n).flip η ∘ₗ
            (sheafH0_coeff R n).symm.toLinearMap)) z.1.2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [p1ArithDualityCoeff_h1, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    sheafH_Dinv_geometric_tensorWith, p1ArithDuality_h1_symm_tmul]

end ArithCoh.P1Geom
