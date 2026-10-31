import RequestProject.Mumford.LocalDeterminantCoordinates
import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! # § Lambda (worker wF3), part A: the determinant lattice of `λ(RΓ)` when `H¹ ≅ 𝓞_K` or `H¹ = 0`

Pure commutative algebra over `𝓞_K`, in exactly the shape of FRR's
`ArithCoh.Faltings.Lambda.RGamma.lambdaLattice`
(`rr/FaltingsLambdaRGammaLine.lean`): `𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹`, with
`𝔡(Hᵠ) = frac (IntegralDeterminantData.ofBasis (𝓞 K) K Hᵠ bᵩ).lattice` for an arbitrary generic basis `bᵩ`
and `𝔱(Hᵠ)` any integral ideal of norm `#(Hᵠ)_tors`.

* `frrLambda_torsionIdeal_eq_top`: if `M` is torsion-free, an ideal of norm `#M_tors` is `⊤`.
* `frrLambdaGenCoord e b = det_b (1 ⊗ e⁻¹(1))` for `e : M ≃ 𝓞_K`; `frrLambda_rank_eq_one`,
  `frrLambda_genCoord_ne_zero`, and **`frrLambda_detIdeal_of_equiv`**: `𝔡_b(M) = (det_b(1 ⊗ e⁻¹ 1))`.
* `frrLambda_detIdeal_of_subsingleton`: `M = 0` forces rank `0` and `𝔡_b(M) = 1`.
* `frrLambdaFrac` is FRR's `ActualRR.fractionalCoordinates` (the same term, `unitsMulEquivSubmodule.symm`).
* **`frrLambda_lattice_of_h1Equiv`**: `H⁰` torsion-free and `H¹ ≅ 𝓞_K` give
  `𝔡(H⁰)·𝔡(H¹)⁻¹·𝔱(H¹)·𝔱(H⁰)⁻¹ = 𝔡(H⁰)·(u)⁻¹`, `u = frrLambdaGenCoord e b₁ ≠ 0`.
* **`frrLambda_lattice_of_h1Subsingleton`**: `H⁰` torsion-free and `H¹ = 0` give `… = 𝔡(H⁰)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh.DRR ArithCoh.SerreLambda

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K]

theorem frrLambda_torsionIdeal_eq_top {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.IsTorsionFree (𝓞 K) M] (I : Ideal (𝓞 K))
    (hI : Ideal.absNorm I = Nat.card (Submodule.torsion (𝓞 K) M)) : I = ⊤ := by
  have h : Submodule.torsion (𝓞 K) M = ⊥ :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance
  rw [← Ideal.absNorm_eq_one_iff, hI, h]
  simp

theorem frrLambda_torsionFractional_eq_one {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.IsTorsionFree (𝓞 K) M] (I : Ideal (𝓞 K))
    (hI : Ideal.absNorm I = Nat.card (Submodule.torsion (𝓞 K) M)) :
    (I : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  rw [frrLambda_torsionIdeal_eq_top I hI, FractionalIdeal.coeIdeal_top]

section Free

variable {M : Type} [AddCommGroup M] [Module (𝓞 K) M] (e : M ≃ₗ[𝓞 K] 𝓞 K)

def frrLambdaIntegralBasis : Module.Basis (Fin 1) (𝓞 K) M :=
  (Module.Basis.singleton (Fin 1) (𝓞 K)).map e.symm

def frrLambdaGenCoord {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M)) : K :=
  b.det (fun _ => (1 : K) ⊗ₜ[𝓞 K] e.symm 1)

variable {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M))

def frrLambdaIndexEquiv : Fin n ≃ Fin 1 :=
  b.indexEquiv ((frrLambdaIntegralBasis e).baseChange K)

include e b in
theorem frrLambda_rank_eq_one : n = 1 := by
  simpa using Fintype.card_congr (frrLambdaIndexEquiv e b)

theorem frrLambda_reindex_baseChange :
    ⇑(((frrLambdaIntegralBasis e).reindex (frrLambdaIndexEquiv e b).symm).baseChange K) =
      fun _ => (1 : K) ⊗ₜ[𝓞 K] e.symm 1 := by
  funext i
  simp [frrLambdaIntegralBasis, Module.Basis.baseChange_apply, Module.Basis.reindex_apply]

theorem frrLambda_genCoord_ne_zero : frrLambdaGenCoord e b ≠ 0 := by
  unfold frrLambdaGenCoord
  rw [← frrLambda_reindex_baseChange e b]
  exact (b.isUnit_det _).ne_zero

theorem frrLambda_detIdeal_of_equiv :
    detIdeal b (canLattice (𝓞 K) K M) = Submodule.span (𝓞 K) {frrLambdaGenCoord e b} := by
  rw [ArithCoh.Mumford.detIdeal_canLattice_integralBasis
    ((frrLambdaIntegralBasis e).reindex (frrLambdaIndexEquiv e b).symm) b,
    frrLambda_reindex_baseChange]
  rfl

end Free


section Subsingleton

variable {M : Type} [AddCommGroup M] [Module (𝓞 K) M] [Subsingleton M]
  {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M))

instance frrLambda_tensor_subsingleton : Subsingleton (K ⊗[𝓞 K] M) := inferInstance

include b in
theorem frrLambda_rank_eq_zero : n = 0 := by
  by_contra h
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  exact b.ne_zero i (Subsingleton.elim _ _)

theorem frrLambda_detIdeal_of_subsingleton : detIdeal b (canLattice (𝓞 K) K M) = 1 := by
  obtain rfl := frrLambda_rank_eq_zero b
  unfold detIdeal
  have : Set.range (fun v : Fin 0 → canLattice (𝓞 K) K M => b.det (fun i => (v i : K ⊗[𝓞 K] M))) =
      {1} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, Module.Basis.det_isEmpty,
      AlternatingMap.constOfIsEmpty_apply]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨Fin.elim0, h.symm⟩⟩
  rw [this, Submodule.one_eq_span]

end Subsingleton


section Lattice

/-- FRR's `ActualRR.fractionalCoordinates` (the same term). -/
abbrev frrLambdaFrac (I : (Submodule (𝓞 K) K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (FractionalIdeal.unitsMulEquivSubmodule (S := (𝓞 K)⁰) (P := K)).symm I

theorem frrLambdaFrac_coe (I : (Submodule (𝓞 K) K)ˣ) :
    ((frrLambdaFrac I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = I := rfl

theorem frrLambdaFrac_ofBasis_of_equiv {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.Finite (𝓞 K) M] (e : M ≃ₗ[𝓞 K] 𝓞 K) {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M)) :
    (frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice :
        FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (frrLambdaGenCoord e b) := by
  apply FractionalIdeal.coeToSubmodule_injective
  beta_reduce
  rw [frrLambdaFrac_coe, FractionalIdeal.coe_spanSingleton,
    (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice_eq]
  exact frrLambda_detIdeal_of_equiv e b

theorem frrLambdaFrac_ofBasis_of_subsingleton {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.Finite (𝓞 K) M] [Subsingleton M] {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[𝓞 K] M)) :
    frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice = 1 := by
  apply Units.ext
  apply FractionalIdeal.coeToSubmodule_injective
  beta_reduce
  rw [frrLambdaFrac_coe, (IntegralDeterminantData.ofBasis (𝓞 K) K M b).lattice_eq,
    Units.val_one, FractionalIdeal.coe_one]
  exact frrLambda_detIdeal_of_subsingleton b

variable {M0 M1 : Type} [AddCommGroup M0] [Module (𝓞 K) M0] [Module.Finite (𝓞 K) M0]
  [Module.IsTorsionFree (𝓞 K) M0] [AddCommGroup M1] [Module (𝓞 K) M1] [Module.Finite (𝓞 K) M1]
  {n0 n1 : ℕ} (b0 : Module.Basis (Fin n0) K (K ⊗[𝓞 K] M0))
  (b1 : Module.Basis (Fin n1) K (K ⊗[𝓞 K] M1)) (t0 t1 : Ideal (𝓞 K))
  (ht0 : Ideal.absNorm t0 = Nat.card (Submodule.torsion (𝓞 K) M0))
  (ht1 : Ideal.absNorm t1 = Nat.card (Submodule.torsion (𝓞 K) M1))

include ht0 ht1 in
theorem frrLambda_lattice_of_h1Equiv (e : M1 ≃ₗ[𝓞 K] 𝓞 K) :
    ((frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M0 b0).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        ((frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M1 b1).lattice)⁻¹ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)) *
      (t1 : FractionalIdeal (𝓞 K)⁰ K) * (t0 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ =
    (frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M0 b0).lattice :
        FractionalIdeal (𝓞 K)⁰ K) *
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (frrLambdaGenCoord e b1)⁻¹ := by
  haveI : Module.IsTorsionFree (𝓞 K) M1 :=
    e.injective.moduleIsTorsionFree _ (fun r m => e.map_smul r m)
  rw [frrLambda_torsionFractional_eq_one t0 ht0, frrLambda_torsionFractional_eq_one t1 ht1,
    inv_one, mul_one, mul_one, Units.val_inv_eq_inv_val, frrLambdaFrac_ofBasis_of_equiv e b1,
    FractionalIdeal.spanSingleton_inv]

include ht0 ht1 in
theorem frrLambda_lattice_of_h1Subsingleton [Subsingleton M1] :
    ((frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M0 b0).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        ((frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M1 b1).lattice)⁻¹ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)) *
      (t1 : FractionalIdeal (𝓞 K)⁰ K) * (t0 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ =
    (frrLambdaFrac (IntegralDeterminantData.ofBasis (𝓞 K) K M0 b0).lattice :
        FractionalIdeal (𝓞 K)⁰ K) := by
  haveI : Module.IsTorsionFree (𝓞 K) M1 := inferInstance
  rw [frrLambda_torsionFractional_eq_one t0 ht0, frrLambda_torsionFractional_eq_one t1 ht1,
    inv_one, mul_one, mul_one, frrLambdaFrac_ofBasis_of_subsingleton b1, inv_one, Units.val_one,
    mul_one]

end Lattice


end ArithCoh.Deligne.FRR
