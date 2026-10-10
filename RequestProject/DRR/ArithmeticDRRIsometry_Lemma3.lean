module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2

/-!
# DRR isometry — Lemma 3: the master theorems (proved)

The master defect equation, constant pinning, Deligne factorization,
and exact isometry via the Riemann–Roch metric.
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

/-- **Constant pinning.** Every archimedean constant in its exact place. -/
theorem totalDefect_constants {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = I.NC.a_g + m5DeltaF I.lamL2 I.rhsArakelov I.mu
        + (I.NC.c_g + I.NC.shift_2pi) := by
  rw [arithmeticDRR_isometry, I.anomaly_ag, I.faltingsCorrection_cg]

/-- **Deligne's factorization.** With a(g) = (1−g)·a(0). -/
theorem totalDefect_ag_factor {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = (1 - (g : ℝ)) * I.NC.a0 + m5DeltaF I.lamL2 I.rhsArakelov I.mu
        + (I.NC.c_g + I.NC.shift_2pi) := by
  rw [totalDefect_constants, I.NC.ag_factor]

/-- **Exact isometry.** With the Riemann–Roch-adjusted target metric
    (Jorgenson: adjust the Quillen-side metric so the Deligne isomorphism
    becomes an exact isometry, not one up to a multiplicative constant),
    the defect vanishes. -/
theorem arithmeticDRR_exact_isometry {g : ℕ} (I : MetrizedDRRInput g) :
    m5NormDefect I.lamQuillen
      (adjustTarget I.rhsFaltings
        (m5NormDefect I.lamQuillen I.rhsFaltings I.mu)) I.mu = 0 :=
  normDefect_adjust_exact I.lamQuillen I.rhsFaltings I.mu I.mu_ne

end ArithCoh.DRR.Isometry
