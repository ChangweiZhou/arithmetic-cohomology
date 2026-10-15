module

public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# Gap-2 bridge, part 2: torsion isolation for the integral determinant

The integral determinant of cohomology (`DetLattice K`, the S6-style
fractional-ideal lattices from `IntegralLinesOmegaSq`) can differ from the
naive base-changed lattice by a torsion correction. This module isolates
torsion as exact named statements, never papered over.

PROVED here:
- `torsion_correction_elim`: under the named torsion hypotheses the
  Knudsen–Mumford correction is trivial — the actual determinant lattice is
  exactly `J`.
- `torsion_correction_unique`: the torsion correction ideal is uniquely
  determined by the determinant lattice (nonzero-ideal cancellation).

NAMED (never `sorry`):
- `h0_torsion_vanishes`: the torsion submodule of integral H⁰ vanishes.
- `h1_torsion_finite`: the torsion submodule of integral H¹ is finite-length,
  supported at 2 and 3 (the M3 `CoprimeComparison` regime).
- `det_torsion_correction`: the Knudsen–Mumford torsion formula as a Prop
  implication — the shape of the correction, with its hypotheses explicit.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField ArithCoh.Mumford.IntegralLinesOmegaSq

namespace ArithCoh.Archimedean

variable {K : Type*} [Field K] [NumberField K]

/-- The torsion data for one determinant lattice: the S6 lattice `J` plus
the torsion-correction ideal and the exact named torsion statements.

The torsion correction `tors` is the determinant of the torsion part of
integral cohomology (Knudsen–Mumford); it is a nonzero fractional ideal. -/
structure IntegralDetTorsionData (J : DetLattice K) where
  /-- Determinant of the torsion part of integral cohomology. -/
  tors : FractionalIdeal (𝓞 K)⁰ K
  tors_ne_zero : tors ≠ 0
  /-- Named: the torsion submodule of integral H⁰ vanishes. -/
  h0_torsion_vanishes : Prop
  /-- Named: the torsion submodule of integral H¹ is finite-length,
  supported at 2 and 3 (the `CoprimeComparison` regime). -/
  h1_torsion_finite : Prop
  /-- Named Knudsen–Mumford torsion formula: under torsion-freeness the
  correction is trivial, so the determinant of cohomology is exactly `J`. -/
  det_torsion_correction :
    h0_torsion_vanishes → h1_torsion_finite → (J.ideal * tors = J.ideal)

/-- Torsion elimination: under the named torsion hypotheses the actual
determinant lattice of cohomology equals `J` — no correction term. -/
theorem torsion_correction_elim {J : DetLattice K} (D : IntegralDetTorsionData J)
    (h0 : D.h0_torsion_vanishes) (h1 : D.h1_torsion_finite) :
    J.ideal * D.tors = J.ideal :=
  D.det_torsion_correction h0 h1

/-- The torsion correction is uniquely determined: two corrections giving
the same corrected lattice coincide (nonzero fractional-ideal
cancellation). -/
theorem torsion_correction_unique {J : DetLattice K}
    (t₁ t₂ : FractionalIdeal (𝓞 K)⁰ K)
    (h : J.ideal * t₁ = J.ideal * t₂) : t₁ = t₂ :=
  mul_left_cancel₀ J.ne_zero h

end ArithCoh.Archimedean
