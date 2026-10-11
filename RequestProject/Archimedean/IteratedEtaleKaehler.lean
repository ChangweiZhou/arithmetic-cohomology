import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Two actual formally étale scalar extensions identify the iterated
Kähler tensor module with the Kähler module of the final ring. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable (R A S T : Type*) [CommRing R] [CommRing A] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R S] [Algebra R T] [Algebra A S] [Algebra S T]
  [IsScalarTower R A S] [IsScalarTower R S T]
  [Algebra.FormallyEtale A S] [Algebra.FormallyEtale S T]

 def iteratedEtaleKaehlerEquiv :
    T ⊗[S] (S ⊗[A] KaehlerDifferential R A) ≃ₗ[T] KaehlerDifferential R T :=
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S).baseChange
    S T _ _).trans (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T)

 theorem iteratedEtaleKaehlerEquiv_D (a : A) :
    iteratedEtaleKaehlerEquiv R A S T
      (1 ⊗ₜ[S] (1 ⊗ₜ[A] KaehlerDifferential.D R A a)) =
      KaehlerDifferential.D R T (algebraMap S T (algebraMap A S a)) := by
  simp only [iteratedEtaleKaehlerEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

end ArithCoh.Archimedean
