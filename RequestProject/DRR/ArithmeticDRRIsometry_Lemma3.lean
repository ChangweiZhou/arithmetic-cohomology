module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2

/-!
# DRR isometry — Lemma 3: defect cocycles and conditional constants

The elementary defect equation is proved unconditionally from norm functoriality.
The universal Deligne constant requires an EXPLICIT geometric comparison,
not an equation between a fibre-dependent analytic anomaly and a(g).
Adjusting a target norm by its observed defect is a tautological isometry,
not the canonical geometric normalization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- **Master defect equation.** The total defect of the metrized DRR
    isomorphism (Quillen side → Faltings side) decomposes as
    anomaly + δF + Faltings correction.
    δF appears here *defined* (decision A), via `m5DeltaF`. -/
theorem arithmeticDRR_isometry {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = I.anomaly + m5DeltaF I.lamL2 I.rhsArakelov I.mu + I.faltingsCorrection := by
  have h1 := normDefect_comp I.lamQuillen I.lamL2 I.rhsFaltings 1 I.mu
    one_ne_zero I.mu_ne
  rw [mul_one] at h1
  have h2 := normDefect_comp I.lamL2 I.rhsArakelov I.rhsFaltings I.mu 1
    I.mu_ne one_ne_zero
  rw [one_mul] at h2
  rw [h1, h2, I.anomaly_eq, I.faltingsCorrection_eq,
    show m5DeltaF I.lamL2 I.rhsArakelov I.mu
      = m5NormDefect I.lamL2 I.rhsArakelov I.mu from rfl]
  ring

/-- The composite Quillen-to-Arakelov defect is precisely the sum
of (i) the fibre-dependent Quillen/L² spectral defect and (ii) the
fibre-dependent L²-to-Arakelov defect. There is NO assertion here
that the first summand equals the universal constant a(g). -/
theorem deligneComparison_cocycle {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen I.rhsArakelov I.mu =
      I.anomaly + m5DeltaF I.lamL2 I.rhsArakelov I.mu := by
  have h := normDefect_comp I.lamQuillen I.lamL2 I.rhsArakelov 1 I.mu
    one_ne_zero I.mu_ne
  rw [mul_one, I.anomaly_eq] at h
  simpa only [show m5DeltaF I.lamL2 I.rhsArakelov I.mu =
      m5NormDefect I.lamL2 I.rhsArakelov I.mu from rfl] using h

/-- This is the *actual missing geometric input* for constant pinning:
universal a(g) governs the COMPOSITE Deligne comparison, rather than
the varying analytic torsion alone. The biconditional merely spells out
the required cancellation; it does not establish it for a curve. -/
theorem deligneUniversalComparison_iff {g : ℕ} (I : MetrizedDRRInput g) :
    DeligneUniversalComparison I ↔
      I.anomaly + m5DeltaF I.lamL2 I.rhsArakelov I.mu = I.NC.a_g := by
  change m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g ↔ _
  rw [deligneComparison_cocycle I]

/-- **Conditional constant pinning** with no impossible fibrewise hypothesis.
The former assertion `I.anomaly = I.NC.a_g` was false as a universal
geometric modelling principle. Instead, the genuine composite Deligne
normalization must be supplied explicitly by `hDeligne`. -/
theorem totalDefect_constants {g : ℕ} (I : MetrizedDRRInput g)
    (hDeligne : DeligneUniversalComparison I) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = I.NC.a_g + (I.NC.c_g + I.NC.shift_2pi) := by
  have h := normDefect_comp I.lamQuillen I.rhsArakelov I.rhsFaltings
    I.mu 1 I.mu_ne one_ne_zero
  rw [one_mul] at h
  calc
    _ = m5NormDefect I.lamQuillen I.rhsArakelov I.mu +
        m5NormDefect I.rhsArakelov I.rhsFaltings 1 := h
    _ = I.NC.a_g + (I.NC.c_g + I.NC.shift_2pi) := by
      rw [show m5NormDefect I.lamQuillen I.rhsArakelov I.mu =
          I.NC.a_g from hDeligne, I.faltingsCorrection_eq, I.faltingsCorrection_cg]

/-- Deligne's factorization of a(g) after the EXPLICIT geometric
universal-comparison input. This is not the construction of that isometry. -/
theorem totalDefect_ag_factor {g : ℕ} (I : MetrizedDRRInput g)
    (hDeligne : DeligneUniversalComparison I) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = (1 - (g : ℝ)) * I.NC.a0 +
          (I.NC.c_g + I.NC.shift_2pi) := by
  rw [totalDefect_constants I hDeligne, I.NC.ag_factor]

/-- **Tautological norm adjustment.** Rescaling the target by the
observed defect of a supplied scalar forces an isometry algebraically.
This is NOT the geometric or universal RR-adjusted target metric,
whose actual construction is an open DRR obligation. -/
theorem arithmeticDRR_exact_isometry {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen
      (adjustTarget I.rhsFaltings
        (m5NormDefect I.lamQuillen I.rhsFaltings I.mu)) I.mu = 0 :=
  normDefect_adjust_exact I.lamQuillen I.rhsFaltings I.mu I.mu_ne

end ArithCoh.DRR.Isometry
