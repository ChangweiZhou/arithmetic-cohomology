import RequestProject.Parshin.PrymAdelicPacket.AlgebraicLine
import Mathlib.Tactic

/-!
Actual integral tensor objects for the corrected determinant packet.

Each supplied individual Riemann--Roch comparison is an actual linear
equivalence of modules, not an equality of assigned degrees or classes.
The resulting corrected object is shown to have the same Picard class as
A^441 tensor Delta^(-315). A linear equivalence is then selected from that
proved equality. This last selection is NONCANONICAL: the file constructs
neither a natural Deligne--Riemann--Roch transformation nor an isometry.

The standard geometric model is A = <omega,omega>, Delta = O(discriminant),
V_eta = <omega tensor eta,eta>, with a common constant line C. The source
formula for an honest line bundle on a semistable arithmetic surface is
lambda(L)^12 = <L,L tensor omega^(-1)>^6 tensor A tensor Delta.
See Weng, Omega-admissible theory II, section 1.6:
https://www2.math.kyushu-u.ac.jp/~weng/mathann.pdf . The metric version for
regular semistable arithmetic surfaces includes a fixed genus constant;
that is why C is retained as an actual input line and corrected explicitly.

No curve, root sheaf, Deligne pairing, determinant-cohomology producer,
individual DRR equivalence, canonical transformation, Quillen metric,
cohomological torsion correction, or height bound is supplied here.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators

namespace ArithCoh.Parshin.PrymCorrelatedPacket

open PrymAdelicPacket

universe u
variable (R : Type u) [CommRing R]

/-- A genuine positive tensor power, with no chosen line generator. -/
def integralPowerLine (n : ℕ) (L : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (⨂[R] _ : Fin n, L)

instance integralPowerLineInvertible (n : ℕ) (L : ModuleCat.{u} R)
    [Module.Invertible R L] : Module.Invertible R (integralPowerLine R n L) :=
  finite_tensor_invertible R (fun _ : Fin n => L) (fun _ => inferInstance)

theorem integralPowerLine_picard (n : ℕ) (L : ModuleCat.{u} R)
    [Module.Invertible R L] :
    CommRing.Pic.mk R (integralPowerLine R n L) = (CommRing.Pic.mk R L)^n := by
  change CommRing.Pic.mk R (⨂[R] _ : Fin n, L) = _
  rw [finite_tensor_picard R (fun _ : Fin n => L)]
  simp

/-- The target RR tensor object A^13 tensor Delta tensor C. -/
def targetRRLine (A Delta C : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((integralPowerLine R 13 A) ⊗[R] (Delta ⊗[R] C))

instance targetRRLineInvertible (A Delta C : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta] [Module.Invertible R C] :
    Module.Invertible R (targetRRLine R A Delta C) := by
  dsimp [targetRRLine]
  infer_instance

theorem targetRRLine_picard (A Delta C : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta] [Module.Invertible R C] :
    CommRing.Pic.mk R (targetRRLine R A Delta C) =
      (CommRing.Pic.mk R A)^13 * CommRing.Pic.mk R Delta * CommRing.Pic.mk R C := by
  simp only [targetRRLine, CommRing.Pic.mk_tensor, integralPowerLine_picard]
  exact mul_assoc _ _ _ |>.symm

/-- The individual root RR object A tensor Delta tensor V^6 tensor C.
No square-triviality of the root coefficient is needed for this algebra. -/
def rootRRLine (A Delta V C : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (A ⊗[R] (Delta ⊗[R] ((integralPowerLine R 6 V) ⊗[R] C)))

instance rootRRLineInvertible (A Delta V C : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta]
    [Module.Invertible R V] [Module.Invertible R C] :
    Module.Invertible R (rootRRLine R A Delta V C) := by
  dsimp [rootRRLine]
  infer_instance

theorem rootRRLine_picard (A Delta V C : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta]
    [Module.Invertible R V] [Module.Invertible R C] :
    CommRing.Pic.mk R (rootRRLine R A Delta V C) =
      CommRing.Pic.mk R A * CommRing.Pic.mk R Delta *
        (CommRing.Pic.mk R V)^6 * CommRing.Pic.mk R C := by
  simp only [rootRRLine, CommRing.Pic.mk_tensor, integralPowerLine_picard]
  ac_rfl

/-- The packet of twelfth powers, corrected by V_eta^36 and C^315.
It is an actual invertible module even for nonfree supplied lines. -/
def integralCorrectedPacket (L₂ : ModuleCat.{u} R)
    (L V : Fin 63 → ModuleCat.{u} R) (C : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R
    ((packetLine R (integralPowerLine R 12 L₂)
      (fun eta => integralPowerLine R 12 (L eta))) ⊗[R]
      ((integralPowerLine R 315 C) ⊗[R]
        (⨂[R] eta, integralPowerLine R 36 (V eta))))

instance integralCorrectedPacketInvertible (L₂ : ModuleCat.{u} R)
    (L V : Fin 63 → ModuleCat.{u} R) (C : ModuleCat.{u} R)
    [Module.Invertible R L₂] [∀ eta, Module.Invertible R (L eta)]
    [∀ eta, Module.Invertible R (V eta)] [Module.Invertible R C] :
    Module.Invertible R (integralCorrectedPacket R L₂ L V C) := by
  dsimp [integralCorrectedPacket]
  infer_instance

/-- The explicit image packet after applying the supplied individual RR
maps. The remaining normalization to the root-independent line is separate. -/
def integralRRImagePacket (A Delta C : ModuleCat.{u} R)
    (V : Fin 63 → ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R
    ((packetLine R (targetRRLine R A Delta C)
      (fun eta => rootRRLine R A Delta (V eta) C)) ⊗[R]
      ((integralPowerLine R 315 C) ⊗[R]
        (⨂[R] eta, integralPowerLine R 36 (V eta))))

instance integralRRImagePacketInvertible (A Delta C : ModuleCat.{u} R)
    (V : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta]
    [Module.Invertible R C] [∀ eta, Module.Invertible R (V eta)] :
    Module.Invertible R (integralRRImagePacket R A Delta C V) := by
  dsimp [integralRRImagePacket]
  infer_instance

/-- This first comparison is an explicit tensor map built from each
individual RR map and its dual; it uses no Picard-group choice. -/
def individualRRPacketEquiv
    (L₂ A Delta C : ModuleCat.{u} R) (L V : Fin 63 → ModuleCat.{u} R)
    (e₂ : integralPowerLine R 12 L₂ ≃ₗ[R] targetRRLine R A Delta C)
    (e : ∀ eta, integralPowerLine R 12 (L eta) ≃ₗ[R]
      rootRRLine R A Delta (V eta) C) :
    integralCorrectedPacket R L₂ L V C ≃ₗ[R] integralRRImagePacket R A Delta C V :=
  TensorProduct.congr (packetCongr R e₂ e)
    (LinearEquiv.refl R ((integralPowerLine R 315 C) ⊗[R]
      (⨂[R] eta, integralPowerLine R 36 (V eta))))

/-- The root-independent comparison object A^441 tensor Delta^(-315). -/
def canonicalClassLine (A Delta : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((integralPowerLine R 441 A) ⊗[R] (dualPowerLine R 315 Delta))

instance canonicalClassLineInvertible (A Delta : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta] :
    Module.Invertible R (canonicalClassLine R A Delta) := by
  dsimp [canonicalClassLine]
  infer_instance

theorem canonicalClassLine_picard (A Delta : ModuleCat.{u} R)
    [Module.Invertible R A] [Module.Invertible R Delta] :
    CommRing.Pic.mk R (canonicalClassLine R A Delta) =
      (CommRing.Pic.mk R A)^441 * (CommRing.Pic.mk R Delta)^(-(315 : ℤ)) := by
  simp only [canonicalClassLine, CommRing.Pic.mk_tensor, integralPowerLine_picard,
    dualPowerLine_picard, Nat.cast_ofNat]

private theorem corrected_class_calculation {G : Type*} [CommGroup G]
    (a d c : G) (v : Fin 63 → G) :
    ((a^(13 : ℕ)*d*c)^(63 : ℕ) *
      (∏ eta, (a*d*(v eta)^(6 : ℕ)*c)^(-(6 : ℤ)))) *
      (c^(315 : ℕ) * ∏ eta, (v eta)^(36 : ℕ)) =
        a^(441 : ℕ)*d^(-(315 : ℤ)) := by
  have hr : ∀ eta, (a*d*(v eta)^(6 : ℕ)*c)^(-(6 : ℤ)) =
      (a^(-(6 : ℤ))*d^(-(6 : ℤ))*c^(-(6 : ℤ))) * (v eta)^(-(36 : ℤ)) := by
    intro eta
    simp only [mul_zpow]
    group
    ac_rfl
  simp_rw [hr]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hv : (∏ eta, (v eta)^(-(36 : ℤ))) = (∏ eta, (v eta)^(36 : ℕ))⁻¹ := by
    simp only [zpow_neg, zpow_ofNat, Finset.prod_inv_distrib]
  rw [hv]
  simp only [mul_pow]
  have ha : (a^(13 : ℕ))^(63 : ℕ) * (a^(-(6 : ℤ)))^(63 : ℕ) =
      a^(441 : ℕ) := by group
  have hd : d^(63 : ℕ) * (d^(-(6 : ℤ)))^(63 : ℕ) = d^(-(315 : ℤ)) := by group
  have hc : c^(63 : ℕ) * (c^(-(6 : ℤ)))^(63 : ℕ) * c^(315 : ℕ) = 1 := by group
  calc
    _ = ((a^(13 : ℕ))^(63 : ℕ) * (a^(-(6 : ℤ)))^(63 : ℕ)) *
      (d^(63 : ℕ) * (d^(-(6 : ℤ)))^(63 : ℕ)) *
      (c^(63 : ℕ) * (c^(-(6 : ℤ)))^(63 : ℕ) * c^(315 : ℕ)) *
      ((∏ eta, (v eta)^(36 : ℕ))⁻¹ * ∏ eta, (v eta)^(36 : ℕ)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = a^(441 : ℕ)*d^(-(315 : ℤ)) := by rw [ha, hd, hc]; simp

/-- Equality of actual Picard classes, derived from the individual
integral DRR maps. The target corrected-packet comparison is not assumed. -/
theorem integralCorrectedPacket_picard
    (L₂ A Delta C : ModuleCat.{u} R) (L V : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [Module.Invertible R A]
    [Module.Invertible R Delta] [Module.Invertible R C]
    [∀ eta, Module.Invertible R (L eta)] [∀ eta, Module.Invertible R (V eta)]
    (e₂ : integralPowerLine R 12 L₂ ≃ₗ[R] targetRRLine R A Delta C)
    (e : ∀ eta, integralPowerLine R 12 (L eta) ≃ₗ[R]
      rootRRLine R A Delta (V eta) C) :
    CommRing.Pic.mk R (integralCorrectedPacket R L₂ L V C) =
      CommRing.Pic.mk R (canonicalClassLine R A Delta) := by
  have h₂ : CommRing.Pic.mk R (integralPowerLine R 12 L₂) =
      (CommRing.Pic.mk R A)^13 * CommRing.Pic.mk R Delta * CommRing.Pic.mk R C := by
    rw [CommRing.Pic.mk_eq_mk_iff.mpr ⟨e₂⟩, targetRRLine_picard]
  have hroot : ∀ eta, CommRing.Pic.mk R (integralPowerLine R 12 (L eta)) =
      CommRing.Pic.mk R A * CommRing.Pic.mk R Delta *
        (CommRing.Pic.mk R (V eta))^6 * CommRing.Pic.mk R C := by
    intro eta
    rw [CommRing.Pic.mk_eq_mk_iff.mpr ⟨e eta⟩, rootRRLine_picard]
  change CommRing.Pic.mk R
    ((packetLine R (integralPowerLine R 12 L₂)
      (fun eta => integralPowerLine R 12 (L eta))) ⊗[R]
      ((integralPowerLine R 315 C) ⊗[R]
        (⨂[R] eta, integralPowerLine R 36 (V eta)))) = _
  rw [CommRing.Pic.mk_tensor, CommRing.Pic.mk_tensor, packetLine_picard,
    finite_tensor_picard R
      (fun eta => integralPowerLine R 36 (V eta)), canonicalClassLine_picard]
  rw [h₂]
  simp_rw [hroot]
  simp only [integralPowerLine_picard]
  exact corrected_class_calculation _ _ _ _

/-- An actual integral linear equivalence selected from the proved
Picard equality. It is not described as canonical, natural, or isometric. -/
def integralCorrectedPacketEquiv
    (L₂ A Delta C : ModuleCat.{u} R) (L V : Fin 63 → ModuleCat.{u} R)
    [Module.Invertible R L₂] [Module.Invertible R A]
    [Module.Invertible R Delta] [Module.Invertible R C]
    [∀ eta, Module.Invertible R (L eta)] [∀ eta, Module.Invertible R (V eta)]
    (e₂ : integralPowerLine R 12 L₂ ≃ₗ[R] targetRRLine R A Delta C)
    (e : ∀ eta, integralPowerLine R 12 (L eta) ≃ₗ[R]
      rootRRLine R A Delta (V eta) C) :
    integralCorrectedPacket R L₂ L V C ≃ₗ[R] canonicalClassLine R A Delta :=
  Classical.choice (CommRing.Pic.mk_eq_mk_iff.mp
    (integralCorrectedPacket_picard R L₂ A Delta C L V e₂ e))

end ArithCoh.Parshin.PrymCorrelatedPacket
