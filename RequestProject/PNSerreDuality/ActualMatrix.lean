module
public import RequestProject.PNSerreDuality.Pairing
public import RequestProject.PNSerreDuality.CupCech
public import RequestProject.PNSerreDuality.GlobalLaurent
public import RequestProject.PNSerreDuality.H0Monomials
public import RequestProject.PNSerreDuality.TraceCoefficient
public import RequestProject.PNSerreDuality.LaurentMatrix
/-! Identity matrix for the actual cup/trace pairing, using explicit Cech representatives. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.Laurent
namespace ArithCoh.PNSerre
local instance (N k : ℕ) : DecidableEq (H0Idx N k) := Classical.decEq _
variable (R : Type) [CommRing R]
set_option maxHeartbeats 800000 in
theorem serrePairingPN_matrix (m k : ℕ) (b c : H0Idx (m+1) k) :
    serrePairingPN R (Nat.succ_pos m) (k : ℤ)
      (pnMonomialBasis R (Nat.succ_pos m) k b)
      (pnTopBasis (R := R) (Nat.succ_pos m) (-(k : ℤ) - (m+1 : ℕ) - 1)
        ((complementaryIndex (m+1) k).symm c)) =
      if b = c then 1 else 0 := by
  classical
  obtain ⟨z, hz, hdz, hLaur, hclass⟩ := pnTopBasis_apply (R := R) m
    (-(k : ℤ) - (m+1 : ℕ) - 1) ((complementaryIndex (m+1) k).symm c)
  rw [serrePairingPN_apply, hclass]
  have hk : (k : ℤ) + (-(k : ℤ) - (m+1 : ℕ) - 1) = -(((m+1 : ℕ) : ℤ)+1) := by ring
  change pnTrace R (Nat.succ_pos m)
    (globalSectionMulCohomology R (m+1) hk
      (H0AddEquiv (modAb (PNTwist R (m+1) (k : ℤ))) ⊤
        (pnMonomialBasis R (Nat.succ_pos m) k b)) (m+1)
      (pnCechClass (R := R) (N := m+1) (-(k : ℤ) - (m+1 : ℕ) - 1) m z hz hdz)) = _
  rw [globalSectionMulCohomology_cech, pnTrace_laurentC, globalSectionMulCochain_laurent]
  have hs : θ0fun m (k : ℤ)
      (H0AddEquiv (modAb (PNTwist R (m+1) (k : ℤ))) ⊤
        (pnMonomialBasis R (Nat.succ_pos m) k b)) =
      Finsupp.single (fun i => (b.val i : ℤ)) (1 : R) :=
    pnMonomialBasis_laurent R m k b
  rw [hs, hLaur]
  exact laurent_monomial_matrix R (m+1) k b c
end ArithCoh.PNSerre
