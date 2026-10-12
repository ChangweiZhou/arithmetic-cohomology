module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2

/-!
# DRR isometry — Lemma 5: legacy degree interface (inconsistent premise)

Taking Arakelov degrees of the L²→Arakelov leg gives the Noether-shaped
identity 12·hF = W + Dthick + δF − 4g·log(2π) — the M6 (N)/(M) pattern at
the general level. WARNING: the universal bridge is inconsistent, since the same fixed-line
pair may be represented by scalars 1 and 2 with different norm defects.
The conditional consequence is vacuous and must not be used as geometric
Noether; use the fixed-scalar number-field Noether.Comparison instead.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- Arakelov degree data with the standard defect relation. -/
structure IsometryDegreeBridge where
  deg : M5MetrizedLine → ℝ
  /-- Standard Arakelov fact (named hypothesis): the defect is the degree
      discrepancy of the isomorphism. -/
  deg_defect : ∀ (L₁ L₂ : M5MetrizedLine) (μ : ℂ), μ ≠ 0 →
    deg L₁ = deg L₂ + m5NormDefect L₁ L₂ μ

/-- **The (N) shape.** The degree of the master isometry's L²→Arakelov leg
    is 12·hF = W + Dthick + δF − 4g·log(2π), with δF defined (decision A). -/
theorem noether_shape_of_isometry {g : ℕ} (I : MetrizedDRRInput g)
    (B : IsometryDegreeBridge)
    (hF W Dthick : ℝ)
    (hLam : B.deg I.lamL2 = 12 * hF)
    (hRhs : B.deg I.rhsArakelov
      = W + Dthick - 4 * (g : ℝ) * Real.log (2 * Real.pi)) :
    12 * hF = W + Dthick + m5DeltaF I.lamL2 I.rhsArakelov I.mu
      - 4 * (g : ℝ) * Real.log (2 * Real.pi) := by
  have h := B.deg_defect I.lamL2 I.rhsArakelov I.mu I.mu_ne
  rw [hLam, hRhs] at h
  have hD : m5DeltaF I.lamL2 I.rhsArakelov I.mu
      = m5NormDefect I.lamL2 I.rhsArakelov I.mu := rfl
  rw [hD]
  linarith

end ArithCoh.DRR.Isometry
