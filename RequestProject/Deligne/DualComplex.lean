import RequestProject.Deligne.TwoTermDet
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Dual complexes and their determinants (D4b-2, part 1)

Over any commutative ring `R`.

* `pairingDual_natural`: Mathlib's `pairingDual : ⋀ⁿ(M^∨) → (⋀ⁿ M)^∨` is natural in `M`.
* `pairingDual_bijective_of_basis`: it is bijective for free modules. It sends the exterior
  basis of the dual basis to the dual basis of the exterior basis.
* **`pairingDual_bijective`**: it is bijective for every finite projective `P`. The proof
  realizes `P` as a retract of a free module and uses naturality.
* `dualDetEquiv : det(P^∨) ≃ (det P)^∨`.
* `transposeEquiv : Hom(L₁, L₀) ≃ Hom(L₀^∨, L₁^∨)` for finite projective modules (reflexivity).
* **`detDual : det(P^∨[−1]) ≃ det P`.** The dual complex is `P^∨[−1] = (P¹^∨ → P⁰^∨)` with
  differential `−d^∨` (`dualD`), and the determinant is D1's `detCx`:
  `Hom(det P⁰^∨, det P¹^∨) ≃ Hom((det P⁰)^∨, (det P¹)^∨) ≃ Hom(det P¹, det P⁰)`.

This is the determinant-level input to Serre duality, `det Rf_* F ≅ det Rf_* Hom(F, ω)`
(Deligne (7.5)), for two-term complexes.
-/

noncomputable section

open TensorProduct Module exteriorPower

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### `pairingDual` -/

section PairingDual

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Naturality of `pairingDual`.** -/
theorem pairingDual_natural (n : ℕ) (g : M →ₗ[R] N) :
    pairingDual R M n ∘ₗ exteriorPower.map n g.dualMap =
      (exteriorPower.map n g).dualMap ∘ₗ pairingDual R N n := by
  refine exteriorPower.linearMap_ext ?_
  refine AlternatingMap.ext fun f => ?_
  refine exteriorPower.linearMap_ext ?_
  refine AlternatingMap.ext fun v => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, pairingDual_ιMulti_ιMulti, LinearMap.dualMap_apply,
    Function.comp_apply]

variable {F : Type*} [AddCommGroup F] [Module R F]

lemma ιMultiDual_eq_coord {m n : ℕ} (b : Basis (Fin m) R F) (s : Set.powersetCard (Fin m) n) :
    ιMultiDual R n b s = (b.exteriorPower n).coord s := by
  classical
  refine (b.exteriorPower n).ext fun t => ?_
  rw [Basis.coord_apply, Basis.repr_self, basis_apply]
  by_cases h : s = t
  · subst h; rw [ιMultiDual_apply_diag, Finsupp.single_eq_same]
  · rw [ιMultiDual_apply_nondiag R n b s t h]
    simp [Finsupp.single_apply, Ne.symm h]

/-- **`pairingDual` is bijective for free modules.** -/
theorem pairingDual_bijective_of_basis {m n : ℕ} (b : Basis (Fin m) R F) :
    Function.Bijective (pairingDual R F n) := by
  classical
  have h : pairingDual R F n =
      ((b.dualBasis.exteriorPower n).equiv ((b.exteriorPower n).dualBasis)
        (Equiv.refl _)).toLinearMap := by
    refine (b.dualBasis.exteriorPower n).ext fun s => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, basis_apply,
      Basis.coe_dualBasis, Basis.coe_dualBasis, ← ιMultiDual_eq_coord]
    rfl
  rw [h]
  exact LinearEquiv.bijective _

/-- **`pairingDual` is bijective for finite projective modules.** -/
theorem pairingDual_bijective [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Function.Bijective (pairingDual R M n) := by
  obtain ⟨k, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hF := pairingDual_bijective_of_basis (n := n) (Pi.basisFun R (Fin k))
  have nat_g := pairingDual_natural (R := R) n g
  have nat_f := pairingDual_natural (R := R) n f
  have hfg' : g.dualMap ∘ₗ f.dualMap = LinearMap.id := by
    rw [LinearMap.dualMap_comp_dualMap, hfg, LinearMap.dualMap_id]
  constructor
  · intro x y hxy
    have h1 : pairingDual R (Fin k → R) n (exteriorPower.map n f.dualMap x) =
        pairingDual R (Fin k → R) n (exteriorPower.map n f.dualMap y) := by
      rw [← LinearMap.comp_apply, nat_f, LinearMap.comp_apply, hxy, ← LinearMap.comp_apply,
        ← nat_f, LinearMap.comp_apply]
    have h2 := congrArg (exteriorPower.map n g.dualMap) (hF.1 h1)
    rwa [← LinearMap.comp_apply, ← exteriorPower.map_comp, hfg', exteriorPower.map_id,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp, hfg', exteriorPower.map_id] at h2
  · intro φ
    obtain ⟨z, hz⟩ := hF.2 ((exteriorPower.map n f).dualMap φ)
    refine ⟨exteriorPower.map n g.dualMap z, ?_⟩
    rw [← LinearMap.comp_apply, nat_g, LinearMap.comp_apply, hz, ← LinearMap.comp_apply,
      LinearMap.dualMap_comp_dualMap, ← exteriorPower.map_comp, hfg, exteriorPower.map_id,
      LinearMap.dualMap_id, LinearMap.id_apply]

/-- **`det(P^∨) ≃ (det P)^∨`.** -/
def dualDetEquiv [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    ⋀[R]^n (Module.Dual R M) ≃ₗ[R] Module.Dual R (⋀[R]^n M) :=
  LinearEquiv.ofBijective _ (pairingDual_bijective n)

end PairingDual

/-! ### Transposition -/

section Transpose

variable {L0 L1 : Type*} [AddCommGroup L0] [Module R L0] [AddCommGroup L1] [Module R L1]
  [Module.Finite R L0] [Module.Projective R L0] [Module.Finite R L1] [Module.Projective R L1]

/-- **Transposition** `Hom(L₁, L₀) ≃ Hom(L₀^∨, L₁^∨)` for finite projective modules. -/
def transposeEquiv : (L1 →ₗ[R] L0) ≃ₗ[R] (Module.Dual R L0 →ₗ[R] Module.Dual R L1) :=
  LinearEquiv.ofLinear (Module.Dual.transpose (R := R))
    ((LinearEquiv.arrowCongr (Module.evalEquiv R L1).symm (Module.evalEquiv R L0).symm).toLinearMap
      ∘ₗ Module.Dual.transpose (R := R))
    (by
      ext ψ ξ x
      change ξ ((Module.evalEquiv R L0).symm (ψ.dualMap
        ((Module.evalEquiv R L1).symm.symm x))) = ψ ξ x
      have : ξ ((Module.evalEquiv R L0).symm (ψ.dualMap ((Module.evalEquiv R L1).symm.symm x))) =
          Module.evalEquiv R L0 ((Module.evalEquiv R L0).symm
            (ψ.dualMap ((Module.evalEquiv R L1).symm.symm x))) ξ := rfl
      rw [this, LinearEquiv.apply_symm_apply]
      rfl)
    (by
      ext φ x
      change (Module.evalEquiv R L0).symm (φ.dualMap.dualMap
        ((Module.evalEquiv R L1).symm.symm x)) = φ x
      rw [LinearEquiv.symm_apply_eq]
      rfl)

@[simp] lemma transposeEquiv_apply (φ : L1 →ₗ[R] L0) : transposeEquiv φ = φ.dualMap :=
  LinearMap.ext fun l => Module.Dual.transpose_apply φ l

end Transpose

/-! ### The dual complex -/

section DualCx

variable {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]

/-- **The dual complex** `P^∨[−1] = (P¹^∨ → P⁰^∨)`, `r ↦ −(r ∘ d)`. -/
def dualD (d : P0 →ₗ[R] P1) : Module.Dual R P1 →ₗ[R] Module.Dual R P0 := -d.dualMap

/-- **`det(P^∨[−1]) ≃ det P`**: `Hom(det P⁰^∨, det P¹^∨) ≃ Hom(det P¹, det P⁰)`. -/
def detDual (p0 p1 : ℕ) :
    detCx (R := R) (Module.Dual R P1) (Module.Dual R P0) p1 p0 ≃ₗ[R] detCx (R := R) P0 P1 p0 p1 :=
  (LinearEquiv.arrowCongr (dualDetEquiv p0) (dualDetEquiv p1)).trans transposeEquiv.symm

end DualCx

end ArithCoh.Deligne
