import RequestProject.SerreLambda.ArithmeticSerreCanonical
import RequestProject.Parshin.PrymAdelicPacket.AlgebraicLine

set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Geom

namespace ArithCoh.Parshin.PrymProducerBridge

/-!
This adapter obtains the packet's input modules from the arithmetic finite
cohomology models of actual line sheaves. It constructs adjunction-line tensor
twists of supplied coefficient lines. It does not construct a root cover,
certify two-torsion labels, choose Hermitian metrics, or assume an arithmetic
Riemann--Roch comparison.

The determinant lattice can be nonprincipal. Invertibility follows from the
actual unit-submodule determinant lattices, not an integral basis assumption.
-/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The actual arithmetic determinant module, viewed as an input of the
already constructed heterogeneous tensor packet. -/
def arithmeticLine (L : C.X.Modules) (hL : LocallyRankOne L) : ModuleCat (𝓞 K) :=
  ModuleCat.of (𝓞 K) (arithmeticLambdaLine C L hL)

/-- Each factor is an actual invertible submodule of the generic fibre;
ordinary duality and tensoring therefore give an invertible determinant. -/
instance arithmeticLineInvertible (L : C.X.Modules) (hL : LocallyRankOne L) :
    Module.Invertible (𝓞 K) (arithmeticLine C L hL) := by
  dsimp [arithmeticLine, arithmeticLambdaLine, arithmeticModelLambdaLine, LambdaLine]
  infer_instance

theorem arithmeticLine_finite (L : C.X.Modules) (hL : LocallyRankOne L) :
    Module.Finite (𝓞 K) (arithmeticLine C L hL) := inferInstance

theorem arithmeticLine_projective (L : C.X.Modules) (hL : LocallyRankOne L) :
    Module.Projective (𝓞 K) (arithmeticLine C L hL) := inferInstance

/-- Every base change to a local ring is free of rank one. In particular this
applies to the localizations at arithmetic primes; the global line need not
be free. -/
theorem arithmeticLine_local_rank (L : C.X.Modules) (hL : LocallyRankOne L)
    (A : Type) [CommRing A] [Algebra (𝓞 K) A] [IsLocalRing A]
    [StrongRankCondition A] :
    Module.finrank A (A ⊗[𝓞 K] arithmeticLine C L hL) = 1 :=
  Module.Invertible.finrank_eq_one A (A ⊗[𝓞 K] arithmeticLine C L hL)

/-- Determinant transport comes from the original coefficient sheaf
isomorphism and its actual Cech map. -/
def arithmeticLineIsoMap {L M : C.X.Modules}
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) (e : L ≅ M) :
    arithmeticLine C L hL ≃ₗ[𝓞 K] arithmeticLine C M hM :=
  arithmeticLambdaIsoMap C hL hM e

/-- The normalized integral Serre map on the determinant producer. -/
def arithmeticLineSerre (L : C.X.Modules) (hL : LocallyRankOne L) :
    arithmeticLine C L hL ≃ₗ[𝓞 K]
      arithmeticLine C (arithmeticSerreTarget C L hL)
        (arithmeticSerreTarget_locallyRankOne C L hL) :=
  SERRE_lambda C L hL

/-- The actual sheaf map, normalized Serre map, and contravariant target
sheaf map commute without choosing a scalar correction. -/
theorem arithmeticLineSerre_naturality {L M : C.X.Modules}
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) (e : L ≅ M) :
    ((arithmeticLineIsoMap C hL hM e).trans (arithmeticLineSerre C M hM)).trans
      (arithmeticLineIsoMap C
        (arithmeticSerreTarget_locallyRankOne C M hM)
        (arithmeticSerreTarget_locallyRankOne C L hL)
        (arithmeticSerreTargetIso C hL hM e)) = arithmeticLineSerre C L hL :=
  SERRE_lambda_naturality C hL hM e

/-- The literal integral packet formed from determinant producers of actual
coefficient sheaves: lambda(target)^63 tensor the sixth dual powers of the
63 supplied coefficient determinant lines. -/
def arithmeticPacket (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) : ModuleCat (𝓞 K) :=
  PrymAdelicPacket.packetLine (𝓞 K) (arithmeticLine C L₂ h₂)
    (fun η => arithmeticLine C (L η) (hL η))

instance arithmeticPacketInvertible (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) :
    Module.Invertible (𝓞 K) (arithmeticPacket C L₂ h₂ L hL) := by
  dsimp [arithmeticPacket]
  infer_instance

theorem arithmeticPacket_finite (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) :
    Module.Finite (𝓞 K) (arithmeticPacket C L₂ h₂ L hL) := inferInstance

theorem arithmeticPacket_projective (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) :
    Module.Projective (𝓞 K) (arithmeticPacket C L₂ h₂ L hL) := inferInstance

theorem arithmeticPacket_local_rank (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η))
    (A : Type) [CommRing A] [Algebra (𝓞 K) A] [IsLocalRing A]
    [StrongRankCondition A] :
    Module.finrank A (A ⊗[𝓞 K] arithmeticPacket C L₂ h₂ L hL) = 1 :=
  Module.Invertible.finrank_eq_one A (A ⊗[𝓞 K] arithmeticPacket C L₂ h₂ L hL)

/-- Its Picard formula is obtained from the actual tensor module. -/
theorem arithmeticPacket_picard (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) :
    CommRing.Pic.mk (𝓞 K) (arithmeticPacket C L₂ h₂ L hL) =
      (CommRing.Pic.mk (𝓞 K) (arithmeticLine C L₂ h₂)) ^ (63 : ℕ) *
        ∏ η, (CommRing.Pic.mk (𝓞 K) (arithmeticLine C (L η) (hL η))) ^ (-(6 : ℤ)) :=
  PrymAdelicPacket.packetLine_picard (𝓞 K) _ _

/-- Original coefficient sheaf isomorphisms induce an actual integral packet
isomorphism; its construction uses their determinant maps. -/
def arithmeticPacketIsoMap {L₂ M₂ : C.X.Modules}
    (h₂ : LocallyRankOne L₂) (h₂' : LocallyRankOne M₂)
    {L M : Fin 63 → C.X.Modules}
    (hL : ∀ η, LocallyRankOne (L η)) (hM : ∀ η, LocallyRankOne (M η))
    (e₂ : L₂ ≅ M₂) (e : ∀ η, L η ≅ M η) :
    arithmeticPacket C L₂ h₂ L hL ≃ₗ[𝓞 K] arithmeticPacket C M₂ h₂' M hM :=
  PrymAdelicPacket.packetCongr (𝓞 K) (arithmeticLineIsoMap C h₂ h₂' e₂)
    (fun η => arithmeticLineIsoMap C (hL η) (hM η) (e η))

/-- Apply the actual integral normalized Serre map to every constituent.
This transports the packet without replacing a line by its Picard class. -/
def arithmeticPacketSerre (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η)) :
    arithmeticPacket C L₂ h₂ L hL ≃ₗ[𝓞 K]
      arithmeticPacket C (arithmeticSerreTarget C L₂ h₂)
        (arithmeticSerreTarget_locallyRankOne C L₂ h₂)
        (fun η => arithmeticSerreTarget C (L η) (hL η))
        (fun η => arithmeticSerreTarget_locallyRankOne C (L η) (hL η)) :=
  PrymAdelicPacket.packetCongr (𝓞 K) (arithmeticLineSerre C L₂ h₂)
    (fun η => arithmeticLineSerre C (L η) (hL η))

/-- Serre transport preserves the canonical dual evaluation of the actual
packet, with its dual map in the required contravariant direction. -/
theorem arithmeticPacketSerre_evaluation (L₂ : C.X.Modules) (h₂ : LocallyRankOne L₂)
    (L : Fin 63 → C.X.Modules) (hL : ∀ η, LocallyRankOne (L η))
    (φ : Module.Dual (𝓞 K) (arithmeticPacket C L₂ h₂ L hL))
    (x : arithmeticPacket C L₂ h₂ L hL) :
    ((arithmeticPacketSerre C L₂ h₂ L hL).dualMap.symm φ)
      (arithmeticPacketSerre C L₂ h₂ L hL x) = φ x := by
  simp

/-- An actual coefficient sheaf obtained from the constructed adjunction
line, rather than a formal symbol for omega squared. -/
def bicanonicalCoefficient : C.X.Modules :=
  sheafTensor (omegaAdj C) (omegaAdj C)

theorem bicanonicalCoefficient_locallyRankOne :
    LocallyRankOne (bicanonicalCoefficient C) :=
  sheafTensor_locallyRankOne _ _ (omegaAdj_locallyRankOne C) (omegaAdj_locallyRankOne C)

/-- Twist the constructed adjunction line by an actual coefficient line.
No two-torsion property or family of roots is assigned to the input. -/
def rootCoefficient (η : C.X.Modules) : C.X.Modules :=
  sheafTensor (omegaAdj C) η

theorem rootCoefficient_locallyRankOne (η : C.X.Modules)
    (hη : LocallyRankOne η) : LocallyRankOne (rootCoefficient C η) :=
  sheafTensor_locallyRankOne _ _ (omegaAdj_locallyRankOne C) hη

/-- The geometric coefficient-line adapter for the genus-three packet.
The 63 honest coefficient lines are supplied; their construction as a
geometric root cover and their two-torsion identifications remain separate. -/
def prymArithmeticPacket (η : Fin 63 → C.X.Modules)
    (hη : ∀ i, LocallyRankOne (η i)) : ModuleCat (𝓞 K) :=
  arithmeticPacket C (bicanonicalCoefficient C)
    (bicanonicalCoefficient_locallyRankOne C)
    (fun i => rootCoefficient C (η i))
    (fun i => rootCoefficient_locallyRankOne C (η i) (hη i))

instance prymArithmeticPacketInvertible (η : Fin 63 → C.X.Modules)
    (hη : ∀ i, LocallyRankOne (η i)) :
    Module.Invertible (𝓞 K) (prymArithmeticPacket C η hη) := by
  dsimp [prymArithmeticPacket]
  infer_instance

end ArithCoh.Parshin.PrymProducerBridge
