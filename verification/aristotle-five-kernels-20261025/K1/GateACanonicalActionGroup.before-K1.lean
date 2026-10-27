import GateACanonicalActionChain

/-! SOURCE-ONLY global group-law assembly. The private completion extensionality
below is for the node-composition calculation consumed by the original
chain restriction theorem. No source line, eta or RN action is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionGroup
open GateALevelNodeMap GateANodeCuspTheta GateACanonicalActionNode GateACuspThetaLimit GateARootChainToChain
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (φ : R →+* R) (hφ : I.map φ ≤ I)

include hφ in
private theorem node_ext {F G : annulusAlgebra R I q →+* annulusAlgebra R I q}
    (hF : ∀ r : R, F (algebraMap R _ r) = algebraMap R _ (φ r))
    (hG : ∀ r : R, G (algebraMap R _ r) = algebraMap R _ (φ r))
    (hx : F (overlapX R I q) = G (overlapX R I q))
    (hy : F (overlapY R I q) = G (overlapY R I q)) : F = G := by
  letI : IsAdicComplete (annulusIdealOfDefinition R I q) (annulusAlgebra R I q) :=
    (annulus_isAdicRing R I q I.fg_of_isNoetherianRing).toIsAdicComplete
  apply Ideal.Quotient.ringHom_ext
  have hF' : ∀ r : R, (F.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap R _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hF r]; rfl
  have hG' : ∀ r : R, (G.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap R _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hG r]; rfl
  have cont : ∀ (H : annulusRing R I →+* annulusAlgebra R I q),
      (∀ r : R, H (algebraMap R (annulusRing R I) r) = algebraMap R _ (φ r)) →
      ∀ (m : ℕ) (a : annulusRing R I), a ∈ RestrictedPowerSeries.idealOfDefinition R I 2 ^ m →
        H a ∈ annulusIdealOfDefinition R I q ^ m := by
    intro H hH m a ha
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map] at ha
    rw [annulusIdealOfDefinition_eq]
    exact map_pow_mem _ _ H (map_extension_le I I φ hφ H hH) ha
  refine RestrictedPowerSeries.hom_ext (annulusIdealOfDefinition R I q)
    I.fg_of_isNoetherianRing (cont _ hF') (cont _ hG') (fun r => by rw [hF' r, hG' r]) ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy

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
        (integralPhase p K qK r N hN hr τ) * integralPhase p K qK r N hN hr σ := by
  apply Units.ext
  change (integralPhase p K qK r N hN hr (σ*τ) : integralClosure A (Kfield K r N)) =
    integerAction p K qK r N hN hr σ (integralPhase p K qK r N hN hr τ : integralClosure A (Kfield K r N)) *
      (integralPhase p K qK r N hN hr σ : integralClosure A (Kfield K r N))
  apply Subtype.ext
  change (phase p K qK r N hN hr (σ*τ) : Kfield K r N) =
    (integerAction p K qK r N hN hr σ (integralPhase p K qK r N hN hr τ : integralClosure A (Kfield K r N)) : Kfield K r N) *
      (phase p K qK r N hN hr σ : Kfield K r N)
  rw [integerAction_val]
  exact congrArg Units.val (phase_mul p K qK r N hN hr σ τ)

private theorem original_phase_power (σ τ : GK p K) (j : ℤ) :
    integerAction (A := A) p K qK r N hN hr σ
        ((integralPhase p K qK r N hN hr τ ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) *
      ((integralPhase p K qK r N hN hr σ ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) =
      ((integralPhase p K qK r N hN hr (σ*τ) ^ j : (integralClosure A (Kfield K r N))ˣ) :
          integralClosure A (Kfield K r N)) := by
  have h : Units.map (integerAction (A := A) p K qK r N hN hr σ).toMonoidHom
        (integralPhase p K qK r N hN hr τ ^ j) * integralPhase p K qK r N hN hr σ ^ j =
      integralPhase p K qK r N hN hr (σ*τ) ^ j := by
    rw [map_zpow, ← mul_zpow, ← original_phase_mul p K qK r N hN hr σ τ]
  exact congrArg Units.val h

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (q0 : A) (hbase : algebraMap A (PadicAlgCl p) q0 = ((qK : K) : PadicAlgCl p))

private theorem original_node_mul (I0 : Ideal A) (σ τ : GK p K) (i : ℤ) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
      GateASourceConstants.Oring.noetherian r N
    (originalNodeMap p K qK r N hN hr q0 hbase I0 σ i).comp
        (originalNodeMap p K qK r N hN hr q0 hbase I0 τ i) =
      originalNodeMap p K qK r N hN hr q0 hbase I0 (σ*τ) i := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  refine node_ext (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (integerAction p K qK r N hN hr (σ*τ)).toRingHom
    (integerAction_ideal p K qK r N hN hr I0 (σ*τ))
    (F := (originalNodeMap p K qK r N hN hr q0 hbase I0 σ i).comp
      (originalNodeMap p K qK r N hN hr q0 hbase I0 τ i))
    (G := originalNodeMap p K qK r N hN hr q0 hbase I0 (σ*τ) i) ?_ ?_ ?_ ?_
  · intro c
    simp only [originalNodeMap, RingHom.comp_apply, nodeMap_constant]
    congr 1
    exact RingHom.congr_fun (original_coefficient_mul p K qK r N hN hr σ τ) c
  · intro c
    simp only [originalNodeMap, nodeMap_constant]
  · simp only [originalNodeMap, RingHom.comp_apply, nodeMap_x, map_mul, nodeMap_constant]
    rw [← mul_assoc, ← map_mul]
    congr 2
    exact original_phase_power p K qK r N hN hr σ τ i
  · simp only [originalNodeMap, RingHom.comp_apply, nodeMap_y, map_mul, nodeMap_constant]
    rw [← mul_assoc, ← map_mul]
    congr 2
    exact original_phase_power p K qK r N hN hr σ τ (1-i)

/-- Typed original chart equation. Keeping this equation intact avoids
unfolding the source map through dependent coefficient-action proofs. -/
private theorem original_chart (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ : GK p K) (i : ULift.{0} ℤ) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    letI : IsNoetherianRing (integralClosure A (Kfield K r N)) := GateASourceConstants.Oring.noetherian r N
    ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
      (integralPeriod p K qK r N hN hr q0 hbase)
      (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i ≫
        GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ =
      GateACanonicalActionNode.formalNodeMap (radIdeal I0 (Kfield K r N)) (radIdeal I0 (Kfield K r N))
        (integerAction p K qK r N hN hr σ).toRingHom (integerAction_ideal p K qK r N hN hr I0 σ)
        (integralPeriod p K qK r N hN hr q0 hbase) (integralPeriod p K qK r N hN hr q0 hbase)
        (nodeXFactor (A := A) p K qK r N hN hr σ i.down : integralClosure A (Kfield K r N))
        (nodeYFactor (A := A) p K qK r N hN hr σ i.down : integralClosure A (Kfield K r N))
        (original_relation p K qK r N hN hr q0 hbase σ i.down) ≫
      ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
        (integralPeriod p K qK r N hN hr q0 hbase)
        (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) := GateASourceConstants.Oring.noetherian r N
  exact GateACanonicalActionChain.chainMap_node _ _ _ _ _ _ _ i

/-- Contravariant composition law on the SAME original glued chain.
All local maps come from the original GK action and its forced phase. -/
theorem sourceChainMap_mul (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ τ : GK p K) :
    GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 τ ≫
        GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ =
      GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (σ*τ) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  apply (tateChainInvFormalGlueData (integralClosure A (Kfield K r N))
    (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
    (Ideal.fg_of_isNoetherianRing _)).hom_ext
  intro i
  change ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
      (integralPeriod p K qK r N hN hr q0 hbase)
      (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i ≫
      (GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 τ ≫
       GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ) =
    ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
      (integralPeriod p K qK r N hN hr q0 hbase)
      (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i ≫
        GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (σ*τ)
  rw [← Category.assoc, original_chart, Category.assoc, original_chart,
    ← Category.assoc, original_chart]
  congr 1
  unfold GateACanonicalActionNode.formalNodeMap
  rw [spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact original_node_mul p K qK r N hN hr q0 hbase I0 σ τ i.down

private theorem original_phase_one :
    integralPhase (A := A) p K qK r N hN hr (1 : GK p K) = 1 := by
  apply Units.ext
  apply Subtype.ext
  change fieldAction p K qK r N hN hr (1 : GK p K) (period p K r N) / period p K r N = 1
  change period p K r N / period p K r N = 1
  exact div_self (period_ne_zero p K qK r N hN hr)

private theorem original_node_one (I0 : Ideal A) (i : ℤ) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
      GateASourceConstants.Oring.noetherian r N
    originalNodeMap p K qK r N hN hr q0 hbase I0 (1 : GK p K) i = RingHom.id _ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  apply node_ext (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (RingHom.id _) (by simpa using (le_refl (radIdeal I0 (Kfield K r N))))
  · intro c
    simp only [originalNodeMap, nodeMap_constant, RingHom.id_apply]
    congr 1
    apply Subtype.ext
    change (integerAction p K qK r N hN hr (1 : GK p K) c : Kfield K r N) = (c : Kfield K r N)
    rw [integerAction_val]
    apply Subtype.ext
    rfl
  · intro c
    rfl
  · simp only [originalNodeMap, nodeMap_x, nodeXFactor,
      original_phase_one, one_zpow, Units.val_one, map_one, one_mul, RingHom.id_apply]
  · simp only [originalNodeMap, nodeMap_y, nodeYFactor,
      original_phase_one, one_zpow, Units.val_one, map_one, one_mul, RingHom.id_apply]

/-- Identity law on the same original glued chain, checked chartwise. -/
theorem sourceChainMap_one (I0 : Ideal A) (hq0 : q0 ∈ I0) :
    GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (1 : GK p K) = 𝟙 _ := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  apply (tateChainInvFormalGlueData (integralClosure A (Kfield K r N))
    (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
    (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
    (Ideal.fg_of_isNoetherianRing _)).hom_ext
  intro i
  change ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
      (integralPeriod p K qK r N hN hr q0 hbase)
      (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i ≫
        GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 (1 : GK p K) =
    ιT (integralClosure A (Kfield K r N)) (radIdeal I0 (Kfield K r N))
      (integralPeriod p K qK r N hN hr q0 hbase)
      (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0) (Ideal.fg_of_isNoetherianRing _) i ≫ 𝟙 _
  rw [original_chart, Category.comp_id]
  let Jn := annulusIdealOfDefinition (integralClosure A (Kfield K r N))
    (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
  have he := original_node_one p K qK r N hN hr q0 hbase I0 i.down
  have hle : Jn ≤ Jn.comap (originalNodeMap p K qK r N hN hr q0 hbase I0 (1 : GK p K) i.down) := by
    rw [he]
    exact (Ideal.comap_id Jn).ge
  have hn := (locallyRingedSpaceMap_congr Jn Jn
    (originalNodeMap p K qK r N hN hr q0 hbase I0 (1 : GK p K) i.down)
    (RingHom.id _) hle (Ideal.comap_id Jn).ge he).trans (locallyRingedSpaceMap_id Jn)
  simpa only [originalNodeMap, GateACanonicalActionNode.formalNodeMap,
    Category.id_comp] using congrArg
      (fun f => f ≫ GateARootChainToChain.ιT (integralClosure A (Kfield K r N))
        (radIdeal I0 (Kfield K r N)) (integralPeriod p K qK r N hN hr q0 hbase)
        (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
        (Ideal.fg_of_isNoetherianRing _) i) hn

/-- Actual inverse on the same coherent original chain, derived from the
composition and identity laws; no automorphism is postulated. -/
def sourceChainIso (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ : GK p K) :=
  { hom := GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ
    inv := GateACanonicalActionChain.sourceChainMap p K qK r N hN hr q0 hbase I0 hq0 σ⁻¹
    hom_inv_id := by
      rw [sourceChainMap_mul, inv_mul_cancel, sourceChainMap_one]
    inv_hom_id := by
      rw [sourceChainMap_mul, mul_inv_cancel, sourceChainMap_one] : _ ≅ _ }

end Original
end Iut.SourceFaithful.GateACanonicalActionGroup

#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainMap_mul

#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainMap_one

#print axioms Iut.SourceFaithful.GateACanonicalActionGroup.sourceChainIso
