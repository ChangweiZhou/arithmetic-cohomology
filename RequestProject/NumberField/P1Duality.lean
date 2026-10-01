module

public import RequestProject.NumberField.Codifferent
public import RequestProject.SheafCohomology.P1TwistDinv
public import RequestProject.SheafCohomology.CoeffLinear

/-!
# Round 4B, parts X–XI: unconditional arithmetic Serre duality on `ℙ¹_{𝓞_K}`

Let `K` be an arbitrary number field and `𝓞 K` its ring of integers.

* `P1OK K := ℙ¹_{𝓞 K} = Proj 𝓞_K[X₀,X₁]` (the Round-3 scheme over the actual ring of integers).
* `TwistDinvOK K m := O(m) ⊗ d_K⁻¹`, the Round-4A coefficient sheaf with coefficients the Round-1
  module `Dinv ℤ (𝓞 K) = Hom_ℤ(𝓞 K, ℤ)`, which is identified with Mathlib's codifferent fractional
  ideal by (N1) and proved invertible (finite projective of rank one) in
  `RequestProject.NumberField.Codifferent`.

**(N6)** `p1_numberField_arithmetic_duality`: for every `n ∈ ℤ`,

  `ContChar(H^i_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)`   (`i = 0, 1, 2`),

with **no** projectivity hypothesis: the former hypothesis `[Module.Projective (𝓞 K) Dinv]` is
discharged by the instance `ArithCoh.NF.dinv_projective`.  `𝓞 K` carries the discrete topology
(the lattice topology), as in the Round-1/2 tests; `p1_numberField_arithmetic_duality_of_topology`
states the same result for an arbitrary topology on `𝓞 K`.

**(N5) for `Dinv`**: `sheafH_DinvOK_linearEquiv`, an `𝓞 K`-linear
`H^j(ℙ¹, O(m) ⊗ d_K⁻¹) ≃ₗ[𝓞 K] H^j(ℙ¹, O(m)) ⊗_{𝓞 K} d_K⁻¹`.

**(N7)** `p1NFDuality_h1_symm_codifferent`: in degree 1, for `η ∈ H¹(O(-n-2))` and `x` in the
codifferent, the character attached to the class `η ⊗ x ∈ H¹(O(-n-2) ⊗ d_K⁻¹)` sends the class of
a cone cocycle `(q, y)` to `φ_ℝ(y) mod ℤ` where

  `φ(c) = Tr_{K/ℚ}(x · ⟨s_c, η⟩)`

(residue pairing on actual sheaf cohomology, then the trace/codifferent functional).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
  ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.P1Cech ArithCoh.P1Geom

namespace ArithCoh.NF

variable (K : Type u) [Field K] [NumberField K]

/-- **The arithmetic base** `ℙ¹_{𝓞 K}`. -/
abbrev P1OK : Scheme.{u} := P1Proj (𝓞 K)

/-- **The coefficient sheaf** `O(m) ⊗ d_K⁻¹` on `ℙ¹_{𝓞 K}`, an actual sheaf of modules. -/
abbrev TwistDinvOK (m : ℤ) : (P1OK K).Modules := P1TwistDinv (𝓞 K) m

/-- The abelian sheaf underlying `O(m) ⊗ d_K⁻¹`. -/
abbrev twistDinvOKAb (m : ℤ) := twistDinvAb (𝓞 K) m

/-- The former Round-4A hypothesis is now a theorem: the codifferent is projective. -/
example : Module.Projective (𝓞 K) (Dinv ℤ (𝓞 K)) := inferInstance

/-! ### (N5) for the codifferent -/

/-- **(N5), `M = d_K⁻¹`.** `H^j(ℙ¹_{𝓞 K}, O(m) ⊗ d_K⁻¹) ≃ₗ[𝓞 K] H^j(ℙ¹_{𝓞 K}, O(m)) ⊗ d_K⁻¹`
for every `j` (in particular `j = 0, 1`), with the geometric `𝓞 K`-module structures. -/
def sheafH_DinvOK_linearEquiv (j : ℕ) (m : ℤ) :
    (twistDinvOKAb K m).H' j ⊤ ≃ₗ[𝓞 K] (twistAb (𝓞 K) m).H' j ⊤ ⊗[𝓞 K] DinvK K :=
  P1TwistCoeff_sheafH_linearEquiv (𝓞 K) (DinvK K) m j

/-- The linear comparison has the Round-4A comparison (C3) as underlying map. -/
theorem sheafH_DinvOK_linearEquiv_apply (j : ℕ) (m : ℤ) (x : (twistDinvOKAb K m).H' j ⊤) :
    sheafH_DinvOK_linearEquiv K j m x = sheafH_Dinv_geometric (𝓞 K) j m x := rfl

/-! ### (N7): the degree-one pairing is residue + trace -/

variable {K}

/-- The integral functional `c ↦ Tr_{K/ℚ}(x · ⟨s_c, η⟩)` on the coefficient lattice of
`H⁰(ℙ¹_{𝓞 K}, O(n))`: `s_c` is the global section with coefficient vector `c`, `⟨·,·⟩` the residue
pairing on actual sheaf cohomology, and `x` an element of the codifferent. -/
def traceResidueFunctional (n : ℤ) (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤) (x : codiffSub K) :
    P1Cech.Pn0 (𝓞 K) n →ₗ[ℤ] ℤ :=
  (Dinv.toLin (codifferentEquivZDual K x)).comp
    (((sheafSerrePairing (𝓞 K) n).flip η ∘ₗ (sheafH0_coeff (𝓞 K) n).symm.toLinearMap).restrictScalars
      ℤ)

/-- `traceResidueFunctional` is `c ↦ Tr_{K/ℚ}(x · ⟨s_c, η⟩)`. -/
theorem traceResidueFunctional_apply (n : ℤ) (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤)
    (x : codiffSub K) (c : P1Cech.Pn0 (𝓞 K) n) :
    (traceResidueFunctional n η x c : ℚ) =
      Algebra.trace ℚ K ((x : K) *
        (sheafSerrePairing (𝓞 K) n ((sheafH0_coeff (𝓞 K) n).symm c) η : 𝓞 K)) :=
  codifferentEquivZDual_apply K x _

/-- **Agreement with the Round-2 Laurent residue formula.**  If the Čech class of `η` is
represented by the Laurent polynomial `e`, then
`φ(c) = Tr_{K/ℚ}(x · Res(s_c · e))` with `Res` the Round-2 residue pairing `resPairC`. -/
theorem traceResidueFunctional_laurent (n : ℤ) (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤)
    (x : codiffSub K) (e : C1 (𝓞 K))
    (he : P1Twist_sheafH1_linearEquiv (𝓞 K) (-n - 2) η = Submodule.Quotient.mk e)
    (c : P1Cech.Pn0 (𝓞 K) n) :
    (traceResidueFunctional n η x c : ℚ) =
      Algebra.trace ℚ K ((x : K) * (resPairC (𝓞 K) (𝓞 K)
        (P1Twist_sheafH0_linearEquiv (𝓞 K) n ((sheafH0_coeff (𝓞 K) n).symm c) :
          C0 (𝓞 K)).1 e : 𝓞 K)) := by
  rw [traceResidueFunctional_apply, sheafSerrePairing_mk (𝓞 K) n _ η e he]

/-- **Agreement with the Round-1 character-duality map.**  The trace-residue functional is the
Round-1 codifferent duality applied to `c ↦ ⟨s_c, η⟩ • N1(x)`. -/
theorem traceResidueFunctional_eq_round1 (n : ℤ) (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤)
    (x : codiffSub K) :
    codifferentDualEquiv (S := ℤ)
        ((LinearMap.toSpanSingleton (𝓞 K) (Dinv ℤ (𝓞 K)) (codifferentEquivZDual K x)) ∘ₗ
          (sheafSerrePairing (𝓞 K) n).flip η ∘ₗ (sheafH0_coeff (𝓞 K) n).symm.toLinearMap) =
      traceResidueFunctional n η x := by
  ext c
  simp [traceResidueFunctional, codifferentDualEquiv_apply, Dinv.smul_apply]

variable (K)

/-! ### (N6) -/

section AnyTopology

variable [TopologicalSpace (𝓞 K)]

/-- **(N6), degree 0.** `ContChar(H⁰_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H²(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)`. -/
def p1NFDuality_h0 (n : ℤ) : ContChar (H0ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 2 ⊤ :=
  p1ArithDualityCoeff_h0 (𝓞 K) n

/-- **(N6), degree 1.** `ContChar(H¹_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H¹(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)`. -/
def p1NFDuality_h1 (n : ℤ) : ContChar (H1ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 1 ⊤ :=
  p1ArithDualityCoeff_h1 (𝓞 K) n

/-- **(N6), degree 2.** `ContChar(H²_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H⁰(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)`. -/
def p1NFDuality_h2 (n : ℤ) : ContChar (H2ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 0 ⊤ :=
  p1ArithDualityCoeff_h2 (𝓞 K) n

/-- **(N6), arbitrary topology on `𝓞 K`.** -/
theorem p1_numberField_arithmetic_duality_of_topology (n : ℤ) :
    Nonempty (ContChar (H0ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 0 ⊤) :=
  ⟨⟨p1NFDuality_h0 K n⟩, ⟨p1NFDuality_h1 K n⟩, ⟨p1NFDuality_h2 K n⟩⟩

variable {K}

/-- **(N7) The degree-one pairing is residue + trace/codifferent.**  For `η ∈ H¹(ℙ¹_{𝓞 K},
O(-n-2))` and `x` in the codifferent of `K`, the character of `H¹_ar(ℙ¹_{𝓞 K}, O(n))` attached by
(N6) to the actual cohomology class `η ⊗ x ∈ H¹(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)` (the image of `η` under
the sheaf map `s ↦ s ⊗ N1(x)`) sends the class of a cone cocycle `(q, y)` to `φ_ℝ(y) mod ℤ`, where
`φ(c) = Tr_{K/ℚ}(x · ⟨s_c, η⟩)` (`traceResidueFunctional_apply`). -/
theorem p1NFDuality_h1_symm_codifferent (n : ℤ) (η : (twistAb (𝓞 K) (-n - 2)).H' 1 ⊤)
    (x : codiffSub K) (z : Z1cmp (p1D (𝓞 K) n)) :
    (p1NFDuality_h1 K n).symm
        (H'map ((SheafOfModules.toSheaf _).map
          (tensorWith (𝓞 K) (Dinv ℤ (𝓞 K)) (-n - 2) (codifferentEquivZDual K x))) 1 ⊤ η)
        (Submodule.Quotient.mk z) =
      ((realExt (traceResidueFunctional n η x) z.1.2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [p1NFDuality_h1, p1ArithDualityCoeff_h1_symm_tensorWith, traceResidueFunctional_eq_round1]

end AnyTopology

/-! ### (N6) with the lattice (discrete) topology on `𝓞 K` -/

/-- **(N6) Unconditional arithmetic Serre duality on `ℙ¹_{𝓞 K}`.**  For an arbitrary number field
`K` and every `n ∈ ℤ`, with `𝓞 K` discrete:

  `ContChar(H^i_ar(ℙ¹_{𝓞 K}, O(n))) ≃+ H^{2-i}(ℙ¹_{𝓞 K}, O(-n-2) ⊗ d_K⁻¹)`   (`i = 0, 1, 2`),

where `H^{2-i}` is Mathlib's derived-functor sheaf cohomology of the actual coefficient sheaf with
coefficients the codifferent `d_K⁻¹ = Hom_ℤ(𝓞 K, ℤ)` (identified with Mathlib's
`FractionalIdeal.dual ℤ ℚ 1` by `codifferentEquivZDual`).  No projectivity or principality
hypothesis on the codifferent is assumed. -/
theorem p1_numberField_arithmetic_duality (n : ℤ) :
    letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (H0ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 2 ⊤) ∧
      Nonempty (ContChar (H1ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 1 ⊤) ∧
      Nonempty (ContChar (H2ar (𝓞 K) n) ≃+ (twistDinvOKAb K (-n - 2)).H' 0 ⊤) :=
  letI : TopologicalSpace (𝓞 K) := ⊥
  p1_numberField_arithmetic_duality_of_topology K n

end ArithCoh.NF
