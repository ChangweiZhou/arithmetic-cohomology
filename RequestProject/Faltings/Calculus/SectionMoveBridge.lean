module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section move: precise geometric input (Faltings 1984, p. 406)

The paper proves the section-move chi increment as follows (Theorem 3 proof):
> "if we replace D by D + s(B), for a section s of p, property iii) of
> Theorem 1 tells us that the left-hand side changes by χ(s^* O(D + s(B)))
> (apply the obvious short exact sequence). Here s^* O(D + s(B)) is a
> projective R-module of rank 1, which has metrics and therefore Haar
> measures at the infinite places. Furthermore the residue mapping gives
> an isomorphism s^*(ω_X ⊗ O(s(B))) ≅ R, so that ... Finally it is easily
> seen that for projective R-modules of rank 1, χ is equal to the degree,
> as defined in Section 2. As this degree has been used to define the
> intersection product, we see that the left-hand side changes by
> (D + s(B), s(B))."

The proof uses three ingredients:
(a) Theorem 1(iii): metric compatibility for the restriction exact sequence
    `0 → O(D) → O(D+s(B)) → O(D+s(B))|_{s(B)} → 0`, so the χ-increment equals
    the arithmetic degree of the rank-1 projective R-module `s^* O(D+s(B))`.
(b) §2: this degree IS the Arakelov intersection product `(D+s(B), s(B))`,
    by definition of the pairing via pullback degrees.
(c) Residue: `s^*(ω_X ⊗ O(s(B))) ≅ R` is trivial, hence has degree 0, giving
    `(ω + s(B), s(B)) = 0`, i.e. the adjunction formula.

The `SectionGeometricInput` structure below packages (a)+(b) as the
chi-increment equation and (c) as the residue-triviality equation.
Both are genuine arithmetic-geometry inputs: they require an actual
arithmetic surface X → B with a section s, the sheaf O(D), Theorem 1's
determinant metric, and §2's intersection theory. None follows from the
bare `RRData` axioms.

What this file PROVES: the adjunction formula
`(sect,sect) = -(ω,sect)` is a formal consequence of residue-triviality
`(ω+sect, sect) = 0` by bilinearity — so `SectionMoveData` needs only the
two input equations, not three.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- Precise geometric input for the section move (Faltings 1984, p. 406).
    - `sect`: the divisor s(B) for a section s : B → X.
    - `pullback_degree`: Theorem 1(iii) + §2. The χ-increment along the
      section equals the Arakelov intersection with the section.
    - `residue_trivial`: the residue isomorphism s^*(ω_X ⊗ O(s(B))) ≅ R.
      The trivial bundle has degree 0, so (ω + sect, sect) = 0.
    Both fields are OPEN geometric inputs. -/
public structure SectionGeometricInput (R : RRData D) where
  sect : D
  pullback_degree : ∀ d : D,
    R.chi (d + sect) - R.chi d = R.ipair (d + sect) sect
  residue_trivial : R.ipair (R.omega + sect) sect = 0

/-- Adjunction follows from residue-triviality by bilinearity of the pairing.
    This is the computation `(s(B),s(B)) = -(ω,s(B))` from
    `(ω + s(B), s(B)) = 0`. -/
public theorem adjunction_of_residue_trivial (R : RRData D)
    (sect : D) (h : R.ipair (R.omega + sect) sect = 0) :
    R.ipair sect sect = -R.ipair R.omega sect := by
  have hexpand : R.ipair (R.omega + sect) sect
      = R.ipair R.omega sect + R.ipair sect sect :=
    R.toArakelovData.ipair_add_left R.omega sect sect
  rw [hexpand] at h
  linarith

/-- The section move data follows from the geometric input.
    This isolates EXACTLY what the paper's p. 406 argument provides:
    the pullback-degree equation (Theorem 1(iii) + §2) and residue-triviality
    (which implies adjunction). -/
public def sectionMoveData_of_geometricInput (R : RRData D)
    (G : SectionGeometricInput R) : SectionMoveData R where
  sect := G.sect
  adjunction := adjunction_of_residue_trivial R G.sect G.residue_trivial
  chi_pullback := G.pullback_degree

end ArithCoh.Faltings.Calculus
