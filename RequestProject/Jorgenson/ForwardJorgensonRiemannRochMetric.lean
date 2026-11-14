module

public import RequestProject.Jorgenson.ForwardJorgensonGenusZero
public import RequestProject.Jorgenson.ForwardJorgensonGenusOne

/-!
# Jorgenson §9: the Riemann–Roch metric

Definition 9.1: H_{RR,E} = H_{Q,E} · exp(a(g)/6) on every determinant line
detH(E). On a Deligne pairing ⟨L, M⟩ = detH(L⊗M) ⊗ detH(L)⁻¹ ⊗ detH(M)⁻¹ ⊗ detH(O)
the four factors cancel (exponents 1, -1, -1, 1), and on
IC₂(E) = detH(E)⁻¹ ⊗ detH(det E) ⊗ detH(O)^{r-1} the net exponent is r - 1.

Theorem 9.2 (proved here, in log form): if Deligne's isometry-up-to-constant
holds in the form 12 h_{Q,E} = -2r a + r h_{Q,L} + 6 h_{Q,M} - 12 h_{Q,IC₂},
then the Riemann–Roch log-norms satisfy the exact identity.

Sign. The printed (9.1) has +2r a(g); with that sign the RR identity fails by
exactly 4 r a (theorem `theorem_9_2_printed_sign_defect`). The corrected sign is
the one forced by Theorem 9.2's own proof, as in
DRR_JORGENSON_CONVENTION_RECONCILIATION §3.2.

Theorem 9.3 and the O-part of Corollary 9.4 are proved on P¹ from §§5–6.
(9.6) is proved in genus one from §8. The O(1)-part of Corollary 9.4 and the
final "Additional Remark" formula are not reproduced: with
ζ_{O(1)}(0) = -7/6 the d^c-rescaling gives 6 h^c_{RR,O(1)} = -5 log 2π, and the
remark equates a multiple of log 2π with the number ζ(0) = -(2+g)/3; both are
normalization slips in the printed text.
-/

@[expose] public noncomputable section

open Real

namespace ArithCoh.Jorgenson.ForwardRiemannRoch

/-- Net exponent of determinant lines in a Deligne pairing ⟨L, M⟩. -/
def pairingExponent : ℤ := 1 - 1 - 1 + 1

/-- Net exponent of determinant lines in IC₂(E) for rank r. -/
def ic2Exponent (r : ℕ) : ℤ := -1 + 1 + ((r : ℤ) - 1)

theorem pairingExponent_eq : pairingExponent = 0 := by decide

theorem ic2Exponent_eq (r : ℕ) : ic2Exponent r = (r : ℤ) - 1 := by unfold ic2Exponent; ring

/-- Riemann–Roch log-norm of a line built from determinant lines with net
exponent `e`: h_RR = h_Q + e·a/6. -/
def rrLog (a : ℝ) (e : ℤ) (hQ : ℝ) : ℝ := hQ + (e : ℝ) * a / 6

/-- Theorem 9.2 (log form, corrected sign of (9.1)). -/
theorem theorem_9_2 (r : ℕ) (a hE hL hM hIC2 : ℝ)
    (deligne : 12 * hE = -2 * r * a + r * hL + 6 * hM - 12 * hIC2) :
    12 * rrLog a 1 hE =
      r * rrLog a pairingExponent hL + 6 * rrLog a pairingExponent hM -
        12 * rrLog a (ic2Exponent r) hIC2 := by
  unfold rrLog
  rw [pairingExponent_eq, ic2Exponent_eq]
  push_cast
  linarith

/-- With the printed sign +2r a in (9.1) the Riemann–Roch identity fails by 4 r a. -/
theorem theorem_9_2_printed_sign_defect (r : ℕ) (a hE hL hM hIC2 : ℝ)
    (printed : 12 * hE = 2 * r * a + r * hL + 6 * hM - 12 * hIC2) :
    12 * rrLog a 1 hE -
      (r * rrLog a pairingExponent hL + 6 * rrLog a pairingExponent hM -
        12 * rrLog a (ic2Exponent r) hIC2) = 4 * r * a := by
  unfold rrLog
  rw [pairingExponent_eq, ic2Exponent_eq]
  push_cast
  linarith

/-! ### Theorem 9.3 and Corollary 9.4 on P¹ -/

open ArithCoh.Jorgenson.ForwardSphere

/-- h_{Q,O,Ar}(1_O) = log(‖1‖²_{L²}/det*Δ_O) = log vol_Ar - log det*Δ_{O,Ar}. -/
def hQ_O_P1 : ℝ := Real.log (volP1 dAr) - logDetO dAr

/-- h_{Q,S,Ar}(1_S) for 1_S of L²-norm one (h⁰ = h¹ = 0): -log det Δ_{S,Ar}. -/
def hQ_S_P1 : ℝ := -logDetS dAr

/-- a(0) from §6. -/
def a0 : ℝ := deligneA0Jorgenson dAr

/-- Theorem 9.3. -/
theorem theorem_9_3 :
    6 * rrLog a0 1 hQ_O_P1 = 4 * Real.log (2 * π) ∧
    6 * rrLog a0 1 hQ_S_P1 = -2 * Real.log (2 * π) ∧
    6 * (-rrLog a0 1 hQ_S_P1) = 2 * Real.log (2 * π) := by
  have ha := (theorem_6_3 dAr).1
  have h51 := theorem_5_1
  unfold a0 at *
  simp only [rrLog, hQ_O_P1, hQ_S_P1, ha]
  unfold structureConstP1 at *
  push_cast
  refine ⟨by linarith, by linarith, by linarith⟩

/-- d^c-Laplacian log-norm h^c_{Q,O,Ar}(1_O) = log vol_Ar - log det*Δ^c_{O,Ar}. -/
def hQc_O_P1 : ℝ := Real.log (volP1 dAr) - logDetOc dAr

/-- Corollary 9.4, O-part: h^c_{RR,O,Ar}(1_O) = 0. -/
theorem corollary_9_4_O : rrLog a0 1 hQc_O_P1 = 0 := by
  have h := a0_eq_six_cDeltaC_Ar dAr
  unfold a0 rrLog hQc_O_P1
  rw [h]
  push_cast
  ring

/-- (9.7) at g = 0: 6 h_{RR,O} = 4 log 2π + 6 h^c_{RR,O}. -/
theorem equation_9_7_genus_zero :
    6 * rrLog a0 1 hQ_O_P1 = 4 * Real.log (2 * π) + 6 * rrLog a0 1 hQc_O_P1 := by
  unfold rrLog hQ_O_P1 hQc_O_P1 logDetOc
  push_cast
  ring

/-- The extension δ(P¹) := -4 log 2π makes (9.6) hold at g = 0. -/
theorem equation_9_6_genus_zero :
    -4 * Real.log (2 * π) + 8 * Real.log (2 * π) = 6 * rrLog a0 1 hQ_O_P1 := by
  rw [theorem_9_3.1]; ring

/-! ### (9.6) in genus one -/

open ArithCoh.Jorgenson.ForwardElliptic ArithCoh.Jorgenson.ForwardFlatTorus

/-- h_{Q,O,Ar}(1_O) in genus one: log vol_Ar - log det*Δ_{O,Ar} = -c_{Δ,Ar}. -/
def hQ_O_genusOne (a b : ℝ) (hb : 0 < b) : ℝ := -structureConstArakelov a b hb

/-- (9.6) at g = 1: δ(X) + 8 log 2π = 6 h_{RR,O,Ar}(1_O). -/
theorem equation_9_6_genus_one (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    faltingsDeltaGenusOne a b + 8 * Real.log (2 * π) =
      6 * rrLog (jorgensonGenusOneA a b hb c) 1 (hQ_O_genusOne a b hb) := by
  rw [(equations_8_8_8_9 a b hb c).2]
  unfold rrLog hQ_O_genusOne
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardRiemannRoch
