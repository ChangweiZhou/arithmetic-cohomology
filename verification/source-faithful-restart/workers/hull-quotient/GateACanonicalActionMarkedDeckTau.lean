import GateACanonicalActionTauPolynomial
/-! Source draft. The geometric deck parameter is retained in the literal
quadratic-section action. It is NOT set to one via the arithmetic projection.
These polynomial identities alone do not supply H or its marked deck map. -/
noncomputable section
namespace Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau
open MvPolynomial GateACanonicalActionTauPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def deckSubstitution (δ : Sˣ) : MvPolynomial (Fin 2) S →+* MvPolynomial (Fin 2) S :=
  eval₂Hom C ![C (δ : S) * X 0, C ((δ⁻¹ : Sˣ) : S) * X 1]

private theorem deck_monomial_x (δ : Sˣ) (q : S) (m n : ℕ) :
    deckSubstitution δ (C (q^m) * X 0^n) =
      C ((δ^(n : ℤ) : Sˣ) : S) * (C (q^m) * X 0^n) := by
  simp only [deckSubstitution, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X',
    Matrix.cons_val_zero, mul_pow, zpow_natCast, Units.val_pow_eq_pow_val]
  simp only [← map_pow]
  ring

private theorem deck_monomial_y (δ : Sˣ) (q : S) (m n : ℕ) :
    deckSubstitution δ (C (q^m) * X 1^n) =
      C ((δ^(-(n : ℤ)) : Sˣ) : S) * (C (q^m) * X 1^n) := by
  have hδ : (((δ⁻¹ : Sˣ) : S)^n) = ((δ^(-(n : ℤ)) : Sˣ) : S) := by
    simpa only [zpow_neg_one, neg_one_mul] using unit_zpow_natpow δ (-1) n
  simp only [deckSubstitution, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X',
    Matrix.cons_val_one, Matrix.cons_val_zero, mul_pow]
  simp only [← map_pow]
  rw [hδ]
  ring

/-- Geometric deck scales the SAME original tau polynomial by δ^(-(2i+1)). -/
theorem deck_tau (δ : Sˣ) (q : S) (i : ℤ) :
    deckSubstitution δ (tauPolynomial q i) =
      C ((δ^(-(2*i+1)) : Sˣ) : S) * tauPolynomial q i := by
  by_cases hi : 0 ≤ i
  · have hn : 0 ≤ 2*i+1 := by omega
    have hcast : (((2*i+1).toNat : ℕ) : ℤ) = 2*i+1 := Int.toNat_of_nonneg hn
    have hmono := deck_monomial_y δ q (i^2).toNat (2*i+1).toNat
    rw [hcast] at hmono
    simp only [tauPolynomial, if_pos hi]
    exact hmono
  · have hn : 0 ≤ -(2*i+1) := by omega
    have hcast : (((-(2*i+1)).toNat : ℕ) : ℤ) = -(2*i+1) := Int.toNat_of_nonneg hn
    have hmono := deck_monomial_x δ q ((i+1)^2).toNat (-(2*i+1)).toNat
    rw [hcast] at hmono
    simp only [tauPolynomial, if_neg hi]
    exact hmono

/-- Combined coefficient and GEOMETRIC deck action, on the literal polynomial.
The target frame factor must cancel BOTH terms. -/
theorem marked_tau_scaling (φ : R →+* S) (ζ δ : Sˣ) (qR : R) (qS : S)
    (hq : φ qR=(ζ:S)*qS) (i : ℤ) :
    deckSubstitution δ (substitution φ ζ i (tauPolynomial qR i)) =
      C (((ζ^(1+i-i^2) * δ^(-(2*i+1)) : Sˣ) : S)) * tauPolynomial qS i := by
  rw [tau_scaling φ ζ qR qS hq i, map_mul, deck_tau]
  simp only [deckSubstitution, eval₂Hom_C]
  rw [← mul_assoc, ← map_mul, ← Units.val_mul]

/-- The resulting actual local line factor keeps the half-period sign. -/
def markedFrameFactor (ζ δ : Sˣ) (i : ℤ) : Sˣ := ζ^(i^2-i-1) * δ^(2*i+1)

theorem markedFrame_adjacent (ζ δ : Sˣ) (i : ℤ) :
    markedFrameFactor ζ δ (i+1) =
      (δ^2 * ζ^(2*i)) * markedFrameFactor ζ δ i := by
  unfold markedFrameFactor
  rw [adjacent_multiplier]
  have hδ : δ^(2*(i+1)+1) = δ^2 * δ^(2*i+1) := by
    rw [show 2*(i+1)+1 = (2 : ℤ)+(2*i+1) by ring, zpow_add, zpow_ofNat]
  rw [hδ]
  ac_rfl

/-- At the baseline doubled sign, δ is not silently discarded. -/
theorem baseline_sign (δ : Sˣ) : markedFrameFactor 1 δ 0 = δ := by
  simp [markedFrameFactor]
end Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau
#print axioms Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau.deck_tau
#print axioms Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau.marked_tau_scaling
#print axioms Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau.markedFrameFactor
#print axioms Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau.markedFrame_adjacent
#print axioms Iut.SourceFaithful.GateACanonicalActionMarkedDeckTau.baseline_sign
