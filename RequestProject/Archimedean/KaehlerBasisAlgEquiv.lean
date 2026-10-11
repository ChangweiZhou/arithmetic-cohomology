module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.TensorProduct.Free

/-! Transport a proved differential basis through an actual algebra
isomorphism, preserving the literal universal differentials. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

 theorem exists_kaehlerBasis_of_algEquiv
    {R S T ι : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    (e : S ≃ₐ[R] T) (v : ι → S)
    (b : Module.Basis ι S (KaehlerDifferential R S))
    (hb : ∀ j, b j = KaehlerDifferential.D R S (v j)) :
    ∃ b' : Module.Basis ι T (KaehlerDifferential R T),
      ∀ j, b' j = KaehlerDifferential.D R T (e (v j)) := by
  letI algST : Algebra S T := e.toRingHom.toAlgebra
  letI : SMul S T := algST.toSMul
  letI : IsScalarTower R S T :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := S) (A := T)
      fun r => (e.commutes r).symm
  let e' : S ≃ₐ[S] T := { __ := e.toRingEquiv, commutes' := fun _ => rfl }
  letI : IsLocalization (⊥ : Submonoid S) S := IsLocalization.self bot_le
  letI : Algebra.FormallyEtale S S :=
    Algebra.FormallyEtale.of_isLocalization (⊥ : Submonoid S)
  letI : Algebra.FormallyEtale S T := Algebra.FormallyEtale.of_equiv e'
  let τ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  refine ⟨(Algebra.TensorProduct.basis T b).map τ, ?_⟩
  intro j
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

end ArithCoh.Archimedean
