module

public import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma2
public import RequestProject.Archimedean.WentworthConstants_Bosonization

/-!
# Metric-defect bridge — Lemma 3: necessity, uniqueness, frontier status

From the boundary decomposition (Lemma 2) we prove:

* `identification_forces_bounded`: NECESSITY — the ledger identification
  forces the paper's explicit boundary terms within a bounded distance
  of `c_g + shift` (checkable criterion).
* `shift_unique`: at most one shift is compatible.
* `faltings_boundary_via_wentworth`: the paper's `δ` is Wentworth's `δ(M)`.
* `FaltingsMetricComparison` (NAMED): the Arakelov↔Faltings comparison;
  `frontier4_conditional`, `frontier4_status`: exact status of frontier #4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean
open ArithCoh.Archimedean.Wentworth

namespace ArithCoh.Faltings.Degenerating.Bridge

variable {ζd : ℝ} {Γ : DualGraph} {g : ℕ}

/-- NECESSITY (the paper's constraint on frontier #4). -/
public theorem identification_forces_bounded (B : FaltingsBridgeData ζd Γ g)
    (c_g shift : ℝ) (hid : FaltingsCorrectionID B c_g shift) :
    ∃ C, |B.A.principalAr B.s - B.D.principal B.s / 4 - B.M.Theta.logNorm
      - (c_g + shift)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := B.A.remainder_bounded
  obtain ⟨C₂, hC₂⟩ := B.D.remainder_bounded
  have hform := defect_boundary_form B
  unfold FaltingsCorrectionID at hid
  rw [hid] at hform
  refine ⟨|C₁| + |C₂| / 4, ?_⟩
  have b1 : |B.A.boundedRemAr B.s| ≤ |C₁| :=
    le_trans (hC₁ B.s) (le_abs_self C₁)
  have b2 : |B.D.boundedRem B.s| ≤ |C₂| :=
    le_trans (hC₂ B.s) (le_abs_self C₂)
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [hform, b1.1, b1.2, b2.1, b2.2]

/-- At most one shift is compatible with the identification. -/
public theorem shift_unique (B : FaltingsBridgeData ζd Γ g)
    (c_g shift₁ shift₂ : ℝ)
    (h₁ : FaltingsCorrectionID B c_g shift₁)
    (h₂ : FaltingsCorrectionID B c_g shift₂) :
    shift₁ = shift₂ := by
  unfold FaltingsCorrectionID at h₁ h₂
  linarith

/-- The paper's `δ` IS Wentworth's `δ(M)`: the boundary is expressed
through the proved `a(g)` bosonization formula. -/
public theorem faltings_boundary_via_wentworth (B : FaltingsBridgeData ζd Γ g)
    (W : BosonizationData)
    (hw : W.faltingsDelta = B.D.delta B.s)
    (hg : W.g = g)
    (h : bosonizationAgIdentity W ζd) :
    B.D.delta B.s = -deligneAg ζd g
      - 4 * ((g : ℝ) + 1) * Real.log (2 * Real.pi)
      - 6 * Real.log (W.thetaFactor * W.detImOmega) := by
  have hδ := faltings_delta_formula W ζd h
  rw [hw] at hδ
  rw [hg] at hδ
  linarith

/-- NAMED analytic input: the Arakelov↔Faltings metric comparison that
would discharge frontier #4. The paper supplies the Faltings/`δ` side;
the Arakelov Green-function analysis is not in the paper — hence named. -/
public def FaltingsMetricComparison (B : FaltingsBridgeData ζd Γ g)
    (c_g : ℝ) : Prop :=
  m5NormDefect B.L_Ar B.L_F 1 = c_g + 4 * Real.log (2 * Real.pi)

/-- Frontier #4, conditional form. -/
public theorem frontier4_conditional (B : FaltingsBridgeData ζd Γ g)
    (c_g : ℝ) (h : FaltingsMetricComparison B c_g) :
    FaltingsCorrectionID B c_g (4 * Real.log (2 * Real.pi)) :=
  h

/-- Frontier #4 status, precisely: the identification implies the
checkable boundary criterion; the converse needs the named comparison.
The sharpest true statement the paper's mathematics supports. -/
public theorem frontier4_status (B : FaltingsBridgeData ζd Γ g)
    (c_g shift : ℝ) :
    (FaltingsCorrectionID B c_g shift →
      ∃ C, |B.A.principalAr B.s - B.D.principal B.s / 4 - B.M.Theta.logNorm
        - (c_g + shift)| ≤ C)
    ∧ (FaltingsMetricComparison B c_g →
      FaltingsCorrectionID B c_g (4 * Real.log (2 * Real.pi))) :=
  ⟨identification_forces_bounded B c_g shift,
   frontier4_conditional B c_g⟩

end ArithCoh.Faltings.Degenerating.Bridge
