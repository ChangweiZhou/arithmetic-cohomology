module

public import RequestProject.Archimedean.QuillenM5ConventionCore
public import RequestProject.DRR.M5NormDefectAlgebra
public import RequestProject.DRR.ArithmeticDRRIsometryInput
public import Mathlib.Tactic.Linarith

/-!
Source-only convention transport between the exact existing consumers.
Every source, target and map identification is an explicit hypothesis.
No canonical DRR map, metric comparison, or paper constant is constructed.

The parameter b belongs to DeligneIsomInput's exp(b/2) ordinary-norm ratio.
It is deliberately distinct from I.NC.a_g. The DRR source slot already
represents lambda(L)^12: n below is an ADDITIONAL modeled power, not an
instruction to take twelve powers of that slot again. No tensor-power
carrier identification is asserted by powMetrizedLine.

UNCOMPILED candidate. No compiler grant is implied by this file.
-/

@[expose] public noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry.DeligneConventionTransport

/-- Formal ordinary-norm conversion on precisely D's source, target and map. -/
theorem input_defect {b : ℝ} (D : DeligneIsomInput b) :
    m5NormDefect D.src D.tgt D.mu = -(b / 2) := by
  unfold m5NormDefect
  rw [D.defect_eq, Real.log_exp]

/-- Same-direction identification of the complete consumer data. -/
theorem identified_defect {g : ℕ} (I : MetrizedDRRInput g)
    {b : ℝ} (D : DeligneIsomInput b)
    (hsrc : D.src = I.lamQuillen) (htgt : D.tgt = I.rhsArakelov)
    (hmu : D.mu = I.mu) :
    m5NormDefect I.lamQuillen I.rhsArakelov I.mu = -(b / 2) := by
  have h := input_defect D
  rw [hsrc, htgt, hmu] at h
  exact h

/-- No universal constant is assigned: this states exactly which parameter
relation would be required after the three explicit identifications. -/
theorem comparison_iff_parameter {g : ℕ} (I : MetrizedDRRInput g)
    {b : ℝ} (D : DeligneIsomInput b)
    (hsrc : D.src = I.lamQuillen) (htgt : D.tgt = I.rhsArakelov)
    (hmu : D.mu = I.mu) :
    DeligneUniversalComparison I ↔ b = -2 * I.NC.a_g := by
  change m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g ↔ _
  rw [identified_defect I D hsrc htgt hmu]
  constructor <;> intro h <;> linarith

/-- An additional power changes the formal parameter by n, using the
existing normDefect_pow theorem. These are identities of the exact M5
consumer fields, not a replacement for geometric tensor-power maps. -/
theorem powered_comparison_iff_parameter {g : ℕ} (I : MetrizedDRRInput g)
    (n : ℕ) (hn : 0 < n) {b : ℝ} (D : DeligneIsomInput b)
    (hsrc : D.src = powMetrizedLine I.lamQuillen n)
    (htgt : D.tgt = powMetrizedLine I.rhsArakelov n)
    (hmu : D.mu = I.mu ^ n) :
    DeligneUniversalComparison I ↔ b = -2 * (n : ℝ) * I.NC.a_g := by
  have h := input_defect D
  rw [hsrc, htgt, hmu, normDefect_pow _ _ _ n hn] at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g ↔ _
  constructor
  · intro hc
    rw [hc] at h
    linarith
  · intro hb
    rw [hb] at h
    nlinarith

/-- Reversing the map requires both exchanged carriers and the exact
inverse scalar. Merely changing a sign in a named paper constant is not
an input to this theorem. -/
theorem reversed_comparison_iff_parameter {g : ℕ} (I : MetrizedDRRInput g)
    {b : ℝ} (D : DeligneIsomInput b)
    (hsrc : D.src = I.rhsArakelov) (htgt : D.tgt = I.lamQuillen)
    (hmu : D.mu = I.mu⁻¹) :
    DeligneUniversalComparison I ↔ b = 2 * I.NC.a_g := by
  have hd := input_defect D
  rw [hsrc, htgt, hmu] at hd
  have hi := normDefect_comp I.lamQuillen I.rhsArakelov I.lamQuillen
    I.mu I.mu⁻¹ I.mu_ne (inv_ne_zero I.mu_ne)
  have hid : m5NormDefect I.lamQuillen I.lamQuillen 1 = 0 := by
    simp [m5NormDefect, I.lamQuillen.genNorm_pos.ne']
  rw [inv_mul_cancel₀ I.mu_ne, hid, hd] at hi
  change m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g ↔ _
  constructor <;> intro h <;> linarith

end ArithCoh.DRR.Isometry.DeligneConventionTransport
