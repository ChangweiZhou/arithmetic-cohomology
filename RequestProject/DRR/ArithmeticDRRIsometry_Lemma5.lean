module

public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma1
public import RequestProject.DRR.ArithmeticDRRIsometry_Lemma2

/-!
# DRR isometry — Lemma 5: conditional degree-form algebra

The Noether-shaped identity is a rearrangement of a degree relation for
one specified DRR map. The actual arithmetic realization, including its
integral lines, finite-place contributions and degree-sign convention,
is a separate obligation. A positive generator norm alone does not
determine an arithmetic degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- Scoped numerical degree input for the specified L²-to-Arakelov DRR map.

The two degrees belong to the source and target arithmetic realizations,
not to arbitrary `M5MetrizedLine` values. Such a value remembers only one
archimedean generator norm; it forgets integral lattices and finite places.

`deg_defect` is an explicit input in the displayed sign convention. This
file does not construct the arithmetic realization or justify that sign
convention. In particular, it is not asserted for other complex scalars,
and it does not assert that the supplied map has zero norm defect. -/
structure IsometryDegreeBridge {g : ℕ} (I : MetrizedDRRInput g) where
  /-- Degree assigned to the source arithmetic line of this realization. -/
  lamDegree : ℝ
  /-- Degree assigned to the target arithmetic line of this realization. -/
  rhsDegree : ℝ
  /-- The named degree relation for this map only, with the convention
      required by the Noether-shaped algebra below. -/
  deg_defect :
    lamDegree = rhsDegree + m5NormDefect I.lamL2 I.rhsArakelov I.mu

/-- **Conditional (N)-shape algebra.** This rearranges the supplied degree
    relation. It does not construct an arithmetic degree, an integral DRR
    isomorphism, or an isometry of the original metrics. -/
theorem noether_shape_of_isometry {g : ℕ} (I : MetrizedDRRInput g)
    (B : IsometryDegreeBridge I)
    (hF W Dthick : ℝ)
    (hLam : B.lamDegree = 12 * hF)
    (hRhs : B.rhsDegree
      = W + Dthick - 4 * (g : ℝ) * Real.log (2 * Real.pi)) :
    12 * hF = W + Dthick + m5DeltaF I.lamL2 I.rhsArakelov I.mu
      - 4 * (g : ℝ) * Real.log (2 * Real.pi) := by
  have h := B.deg_defect
  rw [hLam, hRhs] at h
  have hD : m5DeltaF I.lamL2 I.rhsArakelov I.mu
      = m5NormDefect I.lamL2 I.rhsArakelov I.mu := rfl
  rw [hD]
  linarith

end ArithCoh.DRR.Isometry
