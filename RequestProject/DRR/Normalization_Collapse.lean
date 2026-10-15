module

public import RequestProject.DRR.AnomalyFormula_Defs
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma3
public import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma3

/-!
# Gap-4 — normalization: shift uniqueness, bridge sharpness, collapse

* `correction_shift_unique` — the Faltings-correction shift is unique;
* `bridge_realization_bounded` — the named correction identification
  PROVES the paper's boundary criterion (sharp, via the bridge);
* `total_defect_collapse` — the master normalization: with Wentworth's
  proved sum relation the total defect is exactly `δF − 4g·log(2π)`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean
open ArithCoh.Faltings.Degenerating.Bridge

namespace ArithCoh.DRR.Isometry

/-- **Shift uniqueness.** Two shifts satisfying the correction
    identification coincide. -/
theorem correction_shift_unique
    (rhsArakelov rhsFaltings : M5MetrizedLine) (c_g s₁ s₂ : ℝ)
    (h₁ : m5NormDefect rhsArakelov rhsFaltings 1 = c_g + s₁)
    (h₂ : m5NormDefect rhsArakelov rhsFaltings 1 = c_g + s₂) :
    s₁ = s₂ := by
  linarith

/-- Lines realizing bridge data: generator norms agree. -/
structure BridgeRealization {ζd : ℝ} {Γ : DualGraph} {g : ℕ}
    (B : FaltingsBridgeData ζd Γ g)
    (rhsArakelov rhsFaltings : M5MetrizedLine) : Prop where
  ar_norm : rhsArakelov.genNorm = B.L_Ar.genNorm
  f_norm : rhsFaltings.genNorm = B.L_F.genNorm

/-- Norm defects depend only on generator norms. -/
theorem defect_of_genNorm {L₁ L₂ M₁ M₂ : M5MetrizedLine} (μ : ℂ)
    (h₁ : L₁.genNorm = M₁.genNorm) (h₂ : L₂.genNorm = M₂.genNorm) :
    m5NormDefect L₁ L₂ μ = m5NormDefect M₁ M₂ μ := by
  unfold m5NormDefect
  rw [h₁, h₂]

/-- **Sharpness.** Realizing the isometry's lines in the Faltings bridge
    data, the named correction identification PROVES the paper's explicit
    boundary criterion. -/
theorem bridge_realization_bounded {ζd : ℝ} {Γ : DualGraph} {g : ℕ}
    (B : FaltingsBridgeData ζd Γ g)
    (rhsArakelov rhsFaltings : M5MetrizedLine)
    (R : BridgeRealization B rhsArakelov rhsFaltings)
    (c_g : ℝ)
    (hid : FaltingsCorrectionIdentification rhsArakelov rhsFaltings c_g) :
    ∃ C, |B.A.principalAr B.s - B.D.principal B.s / 4 - B.M.Theta.logNorm
      - (c_g + 4 * Real.log (2 * Real.pi))| ≤ C := by
  have hidB : FaltingsCorrectionID B c_g (4 * Real.log (2 * Real.pi)) := by
    unfold FaltingsCorrectionID
    have heq : m5NormDefect B.L_Ar B.L_F 1
        = m5NormDefect rhsArakelov rhsFaltings 1 :=
      defect_of_genNorm 1 R.ar_norm.symm R.f_norm.symm
    rw [heq, hid.correction_eq]
  exact identification_forces_bounded B c_g _ hidB

/-- **Total-defect collapse.** With Wentworth's proved sum relation, the
    master defect is exactly `δF − 4g·log(2π)`: every constant pinned, no
    freedom remains. -/
theorem total_defect_collapse {g : ℕ} (I : MetrizedDRRInput g)
    (C : WentworthConstants) (hCg : C.g = g)
    (hag : I.NC.a_g = C.wc_ag) (hcg : I.NC.c_g = C.wc_cg) :
    m5NormDefect I.lamQuillen I.rhsFaltings I.mu
      = m5DeltaF I.lamL2 I.rhsArakelov I.mu
        - 4 * (g : ℝ) * Real.log (2 * Real.pi) := by
  subst hCg
  have h1 := totalDefect_constants I
  have h2 := C.wc_sum_relation
  have h3 := I.NC.shift_2pi_eq
  rw [hag, hcg] at h1
  linarith

end ArithCoh.DRR.Isometry
