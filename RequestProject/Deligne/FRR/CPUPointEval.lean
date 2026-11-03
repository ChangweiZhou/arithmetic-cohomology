import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! # M5b-CPU (6): evaluation of sections at a field-valued point (worker wF3)

`Ω` a field, `w : Spec Ω ⟶ Y`.
* `frrCPU_preimage_eq_top`: an open containing the closed point of `w` pulls back to `⊤`.
* **`frrCPU_stalkClosedPointTo_germ`**: `ψ_w(germ_O b) = Γ(Spec Ω, ⊤) ≅ Ω` applied to `w^♯ b`
  (`w.appLE O ⊤`).
* `frrCPU_map_injective_of_eq`: restriction between equal opens is injective.
* `frrCPU_quasiCompact_of_field`: every morphism out of `Spec Ω` is quasi-compact.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace ArithCoh.Deligne.FRR
universe u
variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] (w : Spec (CommRingCat.of Ω) ⟶ Y)

theorem frrCPU_preimage_eq_top {O : Y.Opens} (hO : w (closedPoint (CommRingCat.of Ω)) ∈ O) :
    (⊤ : (Spec (CommRingCat.of Ω)).Opens) ≤ w ⁻¹ᵁ O :=
  (Scheme.preimage_eq_top_of_closedPoint_mem w hO).ge

/-- Evaluation at the closed point through the stalk equals evaluation of global pull-backs. -/
theorem frrCPU_stalkClosedPointTo_germ {O : Y.Opens} (hO : w (closedPoint (CommRingCat.of Ω)) ∈ O)
    (b : Γ(Y, O)) :
    (Scheme.stalkClosedPointTo w).hom (Y.presheaf.germ O _ hO b) =
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom (w.appLE O ⊤ (frrCPU_preimage_eq_top w hO) b) := by
  have h : Y.presheaf.germ O _ hO ≫ Scheme.stalkClosedPointTo w =
      w.appLE O ⊤ (frrCPU_preimage_eq_top w hO) ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom := by
    rw [Scheme.germ_stalkClosedPointTo, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
      eqToIso.hom, Scheme.Hom.appLE, Category.assoc]
    rfl
  exact congrArg (fun φ => φ.hom b) h

/-- Restriction between two equal opens is injective. -/
theorem frrCPU_map_injective_of_eq {X : Scheme.{u}} {O₁ O₂ : X.Opens} (h : O₂ ≤ O₁)
    (he : O₁ = O₂) : Function.Injective (X.presheaf.map (homOfLE h).op) := by
  subst he
  have : homOfLE h = 𝟙 O₁ := Subsingleton.elim _ _
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact fun _ _ e => e

instance frrCPU_subsingleton_spec_field : Subsingleton (Spec (CommRingCat.of Ω)) :=
  ⟨fun s t => PrimeSpectrum.ext ((Ideal.eq_bot_of_prime s.asIdeal).trans
    (Ideal.eq_bot_of_prime t.asIdeal).symm)⟩

/-- Morphisms out of the spectrum of a field are quasi-compact. -/
theorem frrCPU_quasiCompact_of_field : QuasiCompact w :=
  ⟨fun _ _ _ => (Set.subsingleton_of_subsingleton).isCompact⟩

end ArithCoh.Deligne.FRR
