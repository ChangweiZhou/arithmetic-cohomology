import RequestProject.Deligne.FRR.Steinitz
import RequestProject.Deligne.FRR.FiniteModuleBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Torsion commutes with base change `O_K → O_{K'}` (FRR row X03, higher rank)

FRR's `actualRRHaarChi` has the torsion term `log #M_tors`. For a finitely generated `O_K`-module `M`:
* `M ≅ M_tors × M/M_tors`, since `M/M_tors` is projective (`projective_of_isTorsionFree`);
* `O_{K'} ⊗ M_tors` is finite, so all of it is torsion;
* `O_{K'} ⊗ M/M_tors` is projective, hence flat, hence torsion-free.

* **`card_torsion_tensor_ringOfIntegers`**: `#(O_{K'} ⊗ M)_tors = #(M_tors)^{[K' : K]}`.
-/

open NumberField Module TensorProduct
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

/-- Every element of a finite module over `O_{K'}` is torsion. -/
theorem mem_torsion_of_finite {A : Type*} [AddCommGroup A] [Module (𝓞 K') A] [Finite A] (x : A) :
    x ∈ Submodule.torsion (𝓞 K') A := by
  rw [Submodule.mem_torsion_iff]
  have hc : ((Nat.card A : ℕ) : 𝓞 K') ∈ (𝓞 K')⁰ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨⟨_, hc⟩, ?_⟩
  show ((Nat.card A : ℕ) : 𝓞 K') • x = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact card_nsmul_eq_zero'

/-- Torsion is invariant under linear equivalence. -/
theorem card_torsion_congr {S A B : Type*} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (e : A ≃ₗ[S] B) :
    Nat.card (Submodule.torsion S A) = Nat.card (Submodule.torsion S B) :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    rw [Submodule.mem_torsion_iff, Submodule.mem_torsion_iff, LinearEquiv.coe_toEquiv]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [Submonoid.smul_def, ← e.map_smul, ← Submonoid.smul_def, ha,
        map_zero]⟩,
      fun ⟨a, ha⟩ => ⟨a, e.injective (by rw [map_zero, Submonoid.smul_def, e.map_smul,
        ← Submonoid.smul_def, ha])⟩⟩)

/-- `torsion(A × B) ≅ A` when `A` is all torsion and `B` is torsion-free. -/
theorem card_torsion_prod {S A B : Type*} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (hA : ∀ x : A, x ∈ Submodule.torsion S A)
    (hB : Submodule.torsion S B = ⊥) :
    Nat.card (Submodule.torsion S (A × B)) = Nat.card A := by
  refine Nat.card_congr
    { toFun := fun x => x.1.1
      invFun := fun a => ⟨(a, 0), ?_⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ => ?_
      right_inv := fun a => rfl }
  · obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp (hA a)
    exact (Submodule.mem_torsion_iff _).mpr ⟨c, by simp [hc]⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_torsion_iff _).mp h
    have hb : b ∈ Submodule.torsion S B := (Submodule.mem_torsion_iff _).mpr ⟨c, congrArg Prod.snd hc⟩
    rw [hB, Submodule.mem_bot] at hb
    subst hb
    rfl

/-- **Torsion commutes with base change `O_K → O_{K'}`**:
`#(O_{K'} ⊗ M)_tors = #(M_tors)^{[K' : K]}` for a finitely generated `O_K`-module `M`. -/
theorem card_torsion_tensor_ringOfIntegers (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    [Module.Finite (𝓞 K) M] [Finite (Submodule.torsion (𝓞 K) M)] :
    Nat.card (Submodule.torsion (𝓞 K') (𝓞 K' ⊗[𝓞 K] M)) =
      Nat.card (Submodule.torsion (𝓞 K) M) ^ finrank K K' := by
  let T := Submodule.torsion (𝓞 K) M
  haveI : Module.Projective (𝓞 K) (M ⧸ T) := projective_of_isTorsionFree (M ⧸ T)
  let e₀ := equivKerProdOfProjective T.mkQ T.mkQ_surjective
  let e₁ : M ≃ₗ[𝓞 K] (T × (M ⧸ T)) :=
    e₀.trans (LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ T))
      (LinearEquiv.refl _ _))
  let e : (𝓞 K' ⊗[𝓞 K] M) ≃ₗ[𝓞 K'] ((𝓞 K' ⊗[𝓞 K] T) × (𝓞 K' ⊗[𝓞 K] (M ⧸ T))) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl (𝓞 K') (𝓞 K')) e₁).trans
      (TensorProduct.prodRight (𝓞 K) (𝓞 K') (𝓞 K') T (M ⧸ T))
  have hcard := card_tensor_ringOfIntegers_eq_pow (K := K) (K' := K') (M := T)
  haveI : Finite (𝓞 K' ⊗[𝓞 K] T) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ Nat.card_pos.ne')
  rw [card_torsion_congr e, card_torsion_prod mem_torsion_of_finite (Module.Flat.torsion_eq_bot),
    hcard]

end ArithCoh.Deligne.FRR
