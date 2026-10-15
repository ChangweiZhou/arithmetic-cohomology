module

public import RequestProject.Faltings.Calculus.ArakelovReview_Pair

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — the canonical metric

The paper (p. 392): "There is then a unique metric on `ω_X` for which the
residue mappings are isometries."
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]

/-- §2: the residue-normalized metric on `ω_X` is unique. -/
public theorem canonical_metric_unique (cd : CanonicalData Div Pl)
    (m₁ m₂ : CanonicalMetric Div Pl cd) : m₁ = m₂ := by
  obtain ⟨l₁, h₁⟩ := m₁
  obtain ⟨l₂, h₂⟩ := m₂
  have hl : l₁ = l₂ := by
    funext v P
    rw [h₁ v P, h₂ v P]
  subst hl
  rfl

/-- §2: the residue data determines such a metric — existence. -/
public def canonical_metric_exists (cd : CanonicalData Div Pl) :
    CanonicalMetric Div Pl cd :=
  ⟨cd.resLog, fun v P => rfl⟩

end ArithCoh.Faltings.Calculus
