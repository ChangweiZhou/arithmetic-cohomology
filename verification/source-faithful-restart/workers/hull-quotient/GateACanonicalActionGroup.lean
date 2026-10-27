import GateACanonicalActionChainLaws

/-! Original coefficient and phase cocycles instantiate checked generic chain
laws. The original roots/marks are unchanged. No source-line or TempObj or
canonical E identification is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionGroup
open GateACanonicalActionNode GateACanonicalActionChain
section Original
open ActualGaloisUnits GateASourceConstants GateACanonicalActionConstants GateACanonicalActionIntegers
variable (p : ℕ) [Fact p.Prime]
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (qK : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((qK : K) : PadicAlgCl p))
  {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]

private theorem original_coefficient_mul (σ τ : GK p K) :
    (integerAction (A := A) p K qK r N hN hr σ).toRingHom.comp
        (integerAction p K qK r N hN hr τ).toRingHom =
      (integerAction p K qK r N hN hr (σ*τ)).toRingHom := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change (integerAction p K qK r N hN hr σ (integerAction p K qK r N hN hr τ x) : Kfield K r N) =
    (integerAction p K qK r N hN hr (σ*τ) x : Kfield K r N)
  rw [integerAction_val, integerAction_val, integerAction_val]
  exact congrArg (fun f : Kfield K r N ≃ₐ[K] Kfield K r N => f (x : Kfield K r N))
    (fieldAction_mul p K qK r N hN hr σ τ).symm

private theorem original_phase_mul (σ τ : GK p K) :
    integralPhase (A := A) p K qK r N hN hr (σ*τ) =
      Units.map (integerAction p K qK r N hN hr σ).toMonoidHom
        (integralPhase (A := A) p K qK r N hN hr τ) * integralPhase (A := A) p K qK r N hN hr σ := by
  apply Units.ext
  change (integralPhase (A := A) p K qK r N hN hr (σ*τ) : integralClosure A (Kfield K r N)) =
    integerAction p K qK r N hN hr σ (integralPhase (A := A) p K qK r N hN hr τ : integralClosure A (Kfield K r N)) *
      (integralPhase (A := A) p K qK r N hN hr σ : integralClosure A (Kfield K r N))
  apply Subtype.ext
  change (phase p K qK r N hN hr (σ*τ) : Kfield K r N) =
    (integerAction p K qK r N hN hr σ (integralPhase (A := A) p K qK r N hN hr τ : integralClosure A (Kfield K r N)) : Kfield K r N) *
      (phase p K qK r N hN hr σ : Kfield K r N)
  rw [integerAction_val]
  exact congrArg Units.val (phase_mul p K qK r N hN hr σ τ)

private theorem original_phase_power (σ τ : GK p K) (j : ℤ) :
    integerAction (A := A) p K qK r N hN hr σ
        ((integralPhase (A := A) p K qK r N hN hr τ ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) *
      ((integralPhase (A := A) p K qK r N hN hr σ ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) =
      ((integralPhase (A := A) p K qK r N hN hr (σ*τ) ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) := by
  have h : Units.map (integerAction (A := A) p K qK r N hN hr σ).toMonoidHom
        (integralPhase (A := A) p K qK r N hN hr τ ^ j) * integralPhase (A := A) p K qK r N hN hr σ ^ j =
      integralPhase (A := A) p K qK r N hN hr (σ*τ) ^ j := by
    rw [map_zpow, ← mul_zpow, ← original_phase_mul p K qK r N hN hr σ τ]
  exact congrArg Units.val h

private theorem original_coefficient_one :
    (integerAction (A := A) p K qK r N hN hr (1 : GK p K)).toRingHom = RingHom.id _ := by
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change (integerAction p K qK r N hN hr (1 : GK p K) c : Kfield K r N) = (c : Kfield K r N)
  rw [integerAction_val]
  apply Subtype.ext
  rfl

private theorem original_phase_one :
    integralPhase (A := A) p K qK r N hN hr (1 : GK p K) = 1 := by
  apply Units.ext
  apply Subtype.ext
  change fieldAction p K qK r N hN hr (1 : GK p K) (period p K r N) / period p K r N = 1
  change period p K r N / period p K r N = 1
  exact div_self (period_ne_zero p K qK r N hN hr)

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (q0 : A) (hbase : algebraMap A (PadicAlgCl p) q0 = ((qK : K) : PadicAlgCl p))

/-- Original source multiplication with the explicit arrow convention of Spf. -/
theorem sourceChainMap_mul (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ τ : GK p K) :
    sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ ≫
        sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 τ =
      sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (σ*τ) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  exact GateACanonicalActionChainLaws.chain_comp
    (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
    (integerAction p K qK r N hN hr σ).toRingHom
    (integerAction p K qK r N hN hr τ).toRingHom
    (integerAction p K qK r N hN hr (σ*τ)).toRingHom
    (integerAction_ideal p K qK r N hN hr I0 σ)
    (integerAction_ideal p K qK r N hN hr I0 τ)
    (integerAction_ideal p K qK r N hN hr I0 (σ*τ))
    (integralPhase (A := A) p K qK r N hN hr σ)
    (integralPhase (A := A) p K qK r N hN hr τ)
    (integralPhase (A := A) p K qK r N hN hr (σ*τ))
    (integerAction_period p K qK r N hN hr σ _ (integralPeriod_val p K qK r N hN hr q0 hbase))
    (integerAction_period p K qK r N hN hr τ _ (integralPeriod_val p K qK r N hN hr q0 hbase))
    (integerAction_period p K qK r N hN hr (σ*τ) _ (integralPeriod_val p K qK r N hN hr q0 hbase))
    (original_coefficient_mul p K qK r N hN hr σ τ)
    (original_phase_power p K qK r N hN hr σ τ)

/-- The identity on the same original source chain. -/
theorem sourceChainMap_one (I0 : Ideal A) (hq0 : q0 ∈ I0) :
    sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (1 : GK p K) = 𝟙 _ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  exact (GateACanonicalActionChainLaws.chain_congr
    (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
    (integerAction p K qK r N hN hr (1 : GK p K)).toRingHom (RingHom.id _)
    (integerAction_ideal p K qK r N hN hr I0 (1 : GK p K)) (by simp)
    (integralPhase (A := A) p K qK r N hN hr (1 : GK p K)) 1
    (integerAction_period p K qK r N hN hr (1 : GK p K) _
      (integralPeriod_val p K qK r N hN hr q0 hbase)) (by simp)
    (original_coefficient_one p K qK r N hN hr)
    (original_phase_one p K qK r N hN hr)).trans
      (GateACanonicalActionChainLaws.chain_id
        (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
        (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0))

/-- Actual inverse on the same coherent original chain, derived from the
composition and identity laws; no automorphism is postulated. -/
def sourceChainIso (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ : GK p K) :=
  { hom := GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ
    inv := GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ⁻¹
    hom_inv_id := by
      rw [sourceChainMap_mul, mul_inv_cancel, sourceChainMap_one]
    inv_hom_id := by
      rw [sourceChainMap_mul, inv_mul_cancel, sourceChainMap_one] : _ ≅ _ }

end Original
end Iut.SourceFaithful.GateACanonicalActionGroup
#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainMap_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainMap_one
#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainIso
