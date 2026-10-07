import Mathlib.RingTheory.PicardGroup
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators

namespace ArithCoh.Parshin.PrymAdelicPacket

/-!
The packet below is an actual tensor module. Its inputs are actual
invertible modules, characterized by the bijectivity of their canonical
dual evaluation. No determinant-of-cohomology, root sheaf, metric, or
arithmetic degree is fabricated by this construction.
-/

universe u
variable (R : Type u) [CommRing R]

/-- A finite heterogeneous tensor of invertible modules is invertible.
This produces the canonical evaluation property, rather than assigning a
Picard class to an otherwise unspecified object. -/
theorem finite_tensor_invertible {ι : Type} [Finite ι]
    (L : ι → ModuleCat.{u} R) (hL : ∀ i, Module.Invertible R (L i)) :
    Module.Invertible R (⨂[R] i, L i) := by
  classical
  let P : Type → Prop := fun ι => ∀ (L : ι → ModuleCat.{u} R),
    (∀ i, Module.Invertible R (L i)) → Module.Invertible R (⨂[R] i, L i)
  have main : P ι := by
    apply Finite.induction_empty_option (P := P)
    · intro α β e ih M hM
      letI : ∀ i : α, Module.Invertible R (M (e i)) := fun i => hM (e i)
      letI : Module.Invertible R (⨂[R] i : α, M (e i)) :=
        ih (fun i => M (e i)) (fun i => hM (e i))
      exact Module.Invertible.congr
        ((PiTensorProduct.reindex R (fun i => M (e i)) e).trans
          (PiTensorProduct.congr (fun j =>
            (CategoryTheory.eqToIso (congrArg M (e.apply_symm_apply j))).toLinearEquiv)))
    · intro M hM
      exact Module.Invertible.congr (PiTensorProduct.isEmptyEquiv PEmpty).symm
    · intro α _ ih M hM
      let e : Option α ≃ α ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit α
      let N : α ⊕ PUnit → ModuleCat.{u} R := fun i => M (e.symm i)
      letI : ∀ i, Module.Invertible R (N i) := fun i => hM (e.symm i)
      letI : Module.Invertible R (⨂[R] i : α, N (.inl i)) :=
        ih (fun i => N (.inl i)) (fun i => inferInstance)
      letI : Module.Invertible R (⨂[R] i : PUnit, N (.inr i)) :=
        Module.Invertible.congr (PiTensorProduct.subsingletonEquiv PUnit.unit).symm
      letI : Module.Invertible R ((⨂[R] i : α, N (.inl i)) ⊗[R]
          (⨂[R] i : PUnit, N (.inr i))) := inferInstance
      letI : Module.Invertible R (⨂[R] i, N i) :=
        Module.Invertible.congr (PiTensorProduct.tmulEquivDep R (fun i => N i))
      exact Module.Invertible.congr
        ((PiTensorProduct.reindex R (fun i => N i) e.symm).trans
          (PiTensorProduct.congr (fun j =>
            (CategoryTheory.eqToIso (congrArg M (e.symm_apply_apply j))).toLinearEquiv)))
  exact main L hL

instance finiteTensorInvertible {ι : Type} [Finite ι]
    (L : ι → ModuleCat.{u} R) [∀ i, Module.Invertible R (L i)] :
    Module.Invertible R (⨂[R] i, L i) :=
  finite_tensor_invertible R L (fun _ => inferInstance)

/-- The class formula is derived from the actual finite tensor module. -/
theorem finite_tensor_picard {ι : Type} [Fintype ι]
    (L : ι → ModuleCat.{u} R) [∀ i, Module.Invertible R (L i)] :
    CommRing.Pic.mk R (⨂[R] i, L i) = ∏ i, CommRing.Pic.mk R (L i) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], Prop := fun ι _ =>
    ∀ (M : ι → ModuleCat.{u} R) (hM : ∀ i, Module.Invertible R (M i)),
      letI := hM
      CommRing.Pic.mk R (⨂[R] i, M i) = ∏ i, CommRing.Pic.mk R (M i)
  have main : P ι := by
    apply Fintype.induction_empty_option (P := P)
    · intro α β _ e ih M hM
      letI : Fintype α := Fintype.ofEquiv β e.symm
      letI : ∀ i, Module.Invertible R (M i) := hM
      letI : ∀ i : α, Module.Invertible R (M (e i)) := fun i => hM (e i)
      let equiv := (PiTensorProduct.reindex R (fun i => M (e i)) e).trans
        (PiTensorProduct.congr (fun j =>
          (CategoryTheory.eqToIso (congrArg M (e.apply_symm_apply j))).toLinearEquiv))
      calc
        CommRing.Pic.mk R (⨂[R] i, M i) =
            CommRing.Pic.mk R (⨂[R] i : α, M (e i)) :=
          (CommRing.Pic.mk_eq_mk_iff.mpr ⟨equiv⟩).symm
        _ = ∏ i : α, CommRing.Pic.mk R (M (e i)) :=
          ih (fun i => M (e i)) (fun i => hM (e i))
        _ = ∏ i : β, CommRing.Pic.mk R (M i) :=
          Fintype.prod_equiv e _ _ (fun _ => rfl)
    · intro M hM
      letI : ∀ i, Module.Invertible R (M i) := hM
      simpa using (CommRing.Pic.mk_eq_one_iff.mpr
        ⟨PiTensorProduct.isEmptyEquiv PEmpty⟩ :
          CommRing.Pic.mk R (⨂[R] i : PEmpty, M i) = 1)
    · intro α _ ih M hM
      letI : ∀ i, Module.Invertible R (M i) := hM
      let e : Option α ≃ α ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit α
      let N : α ⊕ PUnit → ModuleCat.{u} R := fun i => M (e.symm i)
      letI : ∀ i, Module.Invertible R (N i) := fun i => hM (e.symm i)
      let equiv := ((PiTensorProduct.tmulEquivDep R (fun i => N i)).trans
        (PiTensorProduct.reindex R (fun i => N i) e.symm)).trans
        (PiTensorProduct.congr (fun j =>
          (CategoryTheory.eqToIso (congrArg M (e.symm_apply_apply j))).toLinearEquiv))
      have hsingle : CommRing.Pic.mk R (⨂[R] i : PUnit, N (.inr i)) =
          CommRing.Pic.mk R (N (.inr PUnit.unit)) :=
        CommRing.Pic.mk_eq_mk_iff.mpr ⟨PiTensorProduct.subsingletonEquiv PUnit.unit⟩
      calc
        CommRing.Pic.mk R (⨂[R] i, M i) =
            CommRing.Pic.mk R ((⨂[R] i : α, N (.inl i)) ⊗[R]
              (⨂[R] i : PUnit, N (.inr i))) :=
          (CommRing.Pic.mk_eq_mk_iff.mpr ⟨equiv⟩).symm
        _ = (∏ i : α, CommRing.Pic.mk R (N (.inl i))) *
            CommRing.Pic.mk R (N (.inr PUnit.unit)) := by
          rw [CommRing.Pic.mk_tensor, ih (fun i => N (.inl i)) (fun _ => inferInstance),
            hsingle]
        _ = ∏ i : Option α, CommRing.Pic.mk R (M i) := by
          simp only [N, e, Equiv.optionEquivSumPUnit_symm_inl,
            Equiv.optionEquivSumPUnit_symm_inr,
            Fintype.prod_option]
          exact mul_comm _ _
  exact main L (fun _ => inferInstance)

/-- Literal sixth tensor power of the dual of a supplied root line. -/
def dualSixthLine (L : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (⨂[R] _ : Fin 6, Module.Dual R L)

instance dualSixthLineInvertible (L : ModuleCat.{u} R) [Module.Invertible R L] :
    Module.Invertible R (dualSixthLine R L) := by
  dsimp [dualSixthLine]
  exact finite_tensor_invertible R
    (fun _ : Fin 6 => ModuleCat.of R (Module.Dual R L)) (fun _ => inferInstance)

theorem dualSixthLine_picard (L : ModuleCat.{u} R) [Module.Invertible R L] :
    CommRing.Pic.mk R (dualSixthLine R L) = (CommRing.Pic.mk R L) ^ (-(6 : ℤ)) := by
  letI : Module.Invertible R (⨂[R] _ : Fin 6, Module.Dual R L) :=
    finite_tensor_invertible R
      (fun _ : Fin 6 => ModuleCat.of R (Module.Dual R L)) (fun _ => inferInstance)
  change CommRing.Pic.mk R (⨂[R] _ : Fin 6, Module.Dual R L) = _
  rw [finite_tensor_picard R (fun _ : Fin 6 => ModuleCat.of R (Module.Dual R L))]
  simp [CommRing.Pic.mk_dual, zpow_neg, zpow_ofNat]

/-- Functoriality uses the actual dual maps, whose direction is reversed. -/
def dualSixthCongr {L M : ModuleCat.{u} R} (e : L ≃ₗ[R] M) :
    dualSixthLine R L ≃ₗ[R] dualSixthLine R M :=
  PiTensorProduct.congr (fun _ : Fin 6 => e.dualMap.symm)

/-- The actual algebraic packet λ₂^⊗63 ⊗ ⨂η (ληᵛ)^⊗6. The input lines
may be nonfree; no choice of generator is made in the definition. -/
def packetLine (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((⨂[R] _ : Fin 63, L₂) ⊗[R] (⨂[R] η, dualSixthLine R (L η)))

instance packetLineInvertible (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Invertible R (packetLine R L₂ L) := by
  letI : Module.Invertible R (⨂[R] _ : Fin 63, L₂) :=
    finite_tensor_invertible R (fun _ : Fin 63 => L₂) (fun _ => inferInstance)
  letI : Module.Invertible R (⨂[R] η, dualSixthLine R (L η)) :=
    finite_tensor_invertible R (fun η => dualSixthLine R (L η)) (fun _ => inferInstance)
  dsimp [packetLine]
  infer_instance

/-- The displayed class is computed from the genuine tensor object. -/
theorem packetLine_picard (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    CommRing.Pic.mk R (packetLine R L₂ L) = (CommRing.Pic.mk R L₂) ^ (63 : ℕ) *
      ∏ η, (CommRing.Pic.mk R (L η)) ^ (-(6 : ℤ)) := by
  change CommRing.Pic.mk R ((⨂[R] _ : Fin 63, L₂) ⊗[R]
    (⨂[R] η, dualSixthLine R (L η))) = _
  rw [CommRing.Pic.mk_tensor, finite_tensor_picard R (fun _ : Fin 63 => L₂),
    finite_tensor_picard R (fun η => dualSixthLine R (L η))]
  simp only [dualSixthLine_picard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Changing the actual input line models gives an actual packet
isomorphism. This is an algebraic adapter for independently supplied
determinant-line comparison maps, not an assertion of their existence. -/
def packetCongr {L₂ M₂ : ModuleCat.{u} R}
    {L M : Fin 63 → ModuleCat.{u} R} (e₂ : L₂ ≃ₗ[R] M₂)
    (e : ∀ η, L η ≃ₗ[R] M η) : packetLine R L₂ L ≃ₗ[R] packetLine R M₂ M :=
  TensorProduct.congr (PiTensorProduct.congr (fun _ : Fin 63 => e₂))
    (PiTensorProduct.congr (fun η => dualSixthCongr R (e η)))

/-- Relabeling roots gives an actual tensor isomorphism; the statement
does not claim that a geometric root cover or its descent has been built. -/
def packetReindex (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    (e : Fin 63 ≃ Fin 63) :
    packetLine R L₂ L ≃ₗ[R] packetLine R L₂ (fun η => L (e.symm η)) :=
  TensorProduct.congr (LinearEquiv.refl R (⨂[R] _ : Fin 63, L₂))
    (PiTensorProduct.reindex R (fun η => dualSixthLine R (L η)) e)

@[simp] theorem packetReindex_tmul (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R) (e : Fin 63 ≃ Fin 63)
    (x : ⨂[R] _ : Fin 63, L₂) (y : ∀ η, dualSixthLine R (L η)) :
    packetReindex R L₂ L e (x ⊗ₜ[R] PiTensorProduct.tprod R y) =
      x ⊗ₜ[R] PiTensorProduct.tprod R (fun η => y (e.symm η)) := by
  change x ⊗ₜ[R] (PiTensorProduct.reindex R
    (fun η => dualSixthLine R (L η)) e (PiTensorProduct.tprod R y)) = _
  rw [PiTensorProduct.reindex_tprod]

theorem packetLine_picard_reindex (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R) (e : Fin 63 ≃ Fin 63)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    CommRing.Pic.mk R (packetLine R L₂ L) =
      CommRing.Pic.mk R (packetLine R L₂ (fun η => L (e.symm η))) :=
  CommRing.Pic.mk_eq_mk_iff.mpr ⟨packetReindex R L₂ L e⟩

/-- The canonical dual evaluation is an actual isomorphism of modules. -/
def packetEvaluation (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Dual R (packetLine R L₂ L) ⊗[R] packetLine R L₂ L ≃ₗ[R] R :=
  Module.Invertible.linearEquiv R (packetLine R L₂ L)

@[simp] theorem packetEvaluation_tmul
    (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)]
    (φ : Module.Dual R (packetLine R L₂ L)) (x : packetLine R L₂ L) :
    packetEvaluation R L₂ L (φ ⊗ₜ[R] x) = φ x := rfl

/-- Canonical evaluation is unchanged by the constructed packet
isomorphism and its contravariant dual. -/
theorem packetEvaluation_natural {L₂ M₂ : ModuleCat.{u} R}
    {L M : Fin 63 → ModuleCat.{u} R}
    [Module.Invertible R L₂] [Module.Invertible R M₂]
    [∀ η, Module.Invertible R (L η)] [∀ η, Module.Invertible R (M η)]
    (e₂ : L₂ ≃ₗ[R] M₂) (e : ∀ η, L η ≃ₗ[R] M η)
    (φ : Module.Dual R (packetLine R L₂ L)) (x : packetLine R L₂ L) :
    packetEvaluation R M₂ M
      ((packetCongr R e₂ e).dualMap.symm φ ⊗ₜ[R] packetCongr R e₂ e x) =
      packetEvaluation R L₂ L (φ ⊗ₜ[R] x) := by
  simp

theorem packetLine_finite (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Finite R (packetLine R L₂ L) := inferInstance

theorem packetLine_projective (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Projective R (packetLine R L₂ L) := inferInstance

/-- Over a local base the constructed invertible packet is actually
free; its global definition still permits nonfree invertible lines. -/
theorem packetLine_free_local [IsLocalRing R]
    (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Free R (packetLine R L₂ L) := inferInstance

theorem packetLine_finrank_local [IsLocalRing R] [StrongRankCondition R]
    (L₂ : ModuleCat.{u} R) (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.finrank R (packetLine R L₂ L) = 1 :=
  Module.Invertible.finrank_eq_one R (packetLine R L₂ L)

/-- Actual dual tensor powers with a freely varying exponent. -/
def dualPowerLine (n : ℕ) (L : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (⨂[R] _ : Fin n, Module.Dual R L)

instance dualPowerLineInvertible (n : ℕ) (L : ModuleCat.{u} R)
    [Module.Invertible R L] : Module.Invertible R (dualPowerLine R n L) :=
  finite_tensor_invertible R
    (fun _ : Fin n => ModuleCat.of R (Module.Dual R L)) (fun _ => inferInstance)

theorem dualPowerLine_picard (n : ℕ) (L : ModuleCat.{u} R) [Module.Invertible R L] :
    CommRing.Pic.mk R (dualPowerLine R n L) =
      (CommRing.Pic.mk R L) ^ (-(n : ℤ)) := by
  letI : Module.Invertible R (⨂[R] _ : Fin n, Module.Dual R L) :=
    finite_tensor_invertible R
      (fun _ : Fin n => ModuleCat.of R (Module.Dual R L)) (fun _ => inferInstance)
  change CommRing.Pic.mk R (⨂[R] _ : Fin n, Module.Dual R L) = _
  rw [finite_tensor_picard R (fun _ : Fin n => ModuleCat.of R (Module.Dual R L))]
  simp [CommRing.Pic.mk_dual]

/-- The exponent 2g may be supplied by a separate genus-dependent
symmetric-square determinant theorem. No such geometric identification
is an input to the algebraic tensor construction itself. -/
def packetLineWithExponent (n : ℕ) (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((⨂[R] _ : Fin 63, L₂) ⊗[R] (⨂[R] η, dualPowerLine R n (L η)))

instance packetLineWithExponentInvertible (n : ℕ) (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    Module.Invertible R (packetLineWithExponent R n L₂ L) := by
  letI : Module.Invertible R (⨂[R] _ : Fin 63, L₂) :=
    finite_tensor_invertible R (fun _ : Fin 63 => L₂) (fun _ => inferInstance)
  letI : Module.Invertible R (⨂[R] η, dualPowerLine R n (L η)) :=
    finite_tensor_invertible R (fun η => dualPowerLine R n (L η)) (fun _ => inferInstance)
  dsimp [packetLineWithExponent]
  infer_instance

theorem packetLineWithExponent_picard (n : ℕ) (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ η, Module.Invertible R (L η)] :
    CommRing.Pic.mk R (packetLineWithExponent R n L₂ L) =
      (CommRing.Pic.mk R L₂) ^ (63 : ℕ) *
        ∏ η, (CommRing.Pic.mk R (L η)) ^ (-(n : ℤ)) := by
  change CommRing.Pic.mk R ((⨂[R] _ : Fin 63, L₂) ⊗[R]
    (⨂[R] η, dualPowerLine R n (L η))) = _
  rw [CommRing.Pic.mk_tensor, finite_tensor_picard R (fun _ : Fin 63 => L₂),
    finite_tensor_picard R (fun η => dualPowerLine R n (L η))]
  simp only [dualPowerLine_picard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

@[simp] theorem packetLineWithExponent_six (L₂ : ModuleCat.{u} R)
    (L : Fin 63 → ModuleCat.{u} R) :
    packetLineWithExponent R 6 L₂ L = packetLine R L₂ L := rfl

end ArithCoh.Parshin.PrymAdelicPacket
