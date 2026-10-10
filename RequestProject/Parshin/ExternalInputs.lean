module

public import RequestProject.Parshin.StableArithmeticCurve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

/-!
# External inputs for (N) and (M) (M1 conditional glue)

This module collects the not-yet-proved inputs for the arithmetic Noether
identity (N) and the Petri modular ledger (M) in ONE cited `ExternalInputs`
record. Every field is a named, cited hypothesis; each will be discharged by
a later milestone (M3 for the finite Mumford orders, M4 for the Petri/χ data,
M5 for the metrics).

Ground rule compliance: NO field asserts a conclusion such as Noether,
normality, or a Hodge basis. The fields are the RAW degree data:
the Mumford degree split, the Deligne-pairing degree, the discriminant degree,
and the χ-section degrees. The conclusions (N) and (M) are THEOREMS
(`arithmetic_noether`, `petri_modular_ledger`) proved from these inputs by
degree bookkeeping.

Decisions (roadmap):
* A: `deltaF` is DEFINED as the archimedean norm defect of the integral
  Mumford isomorphism (L² metric on `λ`, Arakelov metric on the Deligne
  pairing). No Quillen metric is needed.
* B1: the Mumford input is the numerical (powered) integral comparison.
* C: only `L ∈ {𝒪, ω, ω²}` is on the critical path; the χ-section below is
  the `ω²` content.

Metric normalization (frozen): the sign and the `4 * g * log (2 * π)` term
are fixed in `deligne_pairing_deg` once and for all.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithCoh.Parshin

/-- The not-yet-proved inputs for (N) and (M).

* `hF`: Faltings height (L² metric on `λ`; to be constructed in M5).
* `W`: arithmetic self-intersection `ω²` (finite part M2, archimedean M5).
* `deltaF`: archimedean norm defect of the integral Mumford iso (decision A;
  a DEFINITION recorded here, constructed in M5).
* `Ind`: length of the Petri cokernel (to be constructed in M4).
* `S`: archimedean χ-norm sum (to be constructed in M4/M5).
* `DPdeg`, `DDdeg`: the two summands of the Mumford degree split.
* `chiDiv`, `chiArch`: finite / archimedean parts of the χ-section degree. -/
structure ExternalInputs (X : StableArithmeticCurve) where
  hF : ℝ
  W : ℝ
  deltaF : ℝ
  Ind : ℝ
  S : ℝ
  DPdeg : ℝ
  DDdeg : ℝ
  chiDiv : ℝ
  chiArch : ℝ
  /-- Degree of the integral Mumford isomorphism splits into the Deligne
  pairing degree and the discriminant degree.
  Cited: Mumford 1977 (integral form via decision B1); finite part M3. -/
  mumford_deg_split : 12 * hF = DPdeg + DDdeg
  /-- Deligne pairing degree versus the arithmetic self-intersection.
  The `- 4 * g * log (2 * π)` is the frozen metric normalization.
  Cited: Deligne pairing (decision A normalization). -/
  deligne_pairing_deg : DPdeg = W - 4 * (X.genus : ℝ) * Real.log (2 * Real.pi)
  /-- Discriminant degree = finite thickness + archimedean defect.
  Finite part: node order data (M3). Archimedean part: `deltaF` by DEFINITION
  (decision A). -/
  discriminant_deg : DDdeg = Dthick X + deltaF
  /-- Finite divisor degree of the χ-section (M4 Petri; decision C). -/
  chi_finite : chiDiv = 2 * Ind + 2 * Dthick X
  /-- Archimedean χ-norm sum (M4/M5). -/
  chi_arch : chiArch = S
  /-- Degree of `λ ^ 18` via the χ-section (product formula; decision C).
  Sign convention: the archimedean contribution is subtracted. -/
  chi_degree : 18 * hF = chiDiv - chiArch

/-- (N) Arithmetic Noether, for every actual stable curve:
`12 * hF = W + D_thick + δF - 4 * g * log (2 * π)`.
Proved by degree bookkeeping from the cited Mumford inputs. -/
theorem arithmetic_noether (X : StableArithmeticCurve) (E : ExternalInputs X) :
    12 * E.hF = E.W + Dthick X + E.deltaF
      - 4 * (X.genus : ℝ) * Real.log (2 * Real.pi) := by
  linarith [E.mumford_deg_split, E.deligne_pairing_deg, E.discriminant_deg]

/-- (M) Petri modular ledger, for every actual non-hyperelliptic genus-3
stable curve: `18 * hF = 2 * Ind + 2 * D_thick - S`.
Proved by degree bookkeeping from the cited χ-section inputs. -/
theorem petri_modular_ledger (X : StableArithmeticCurve) (E : ExternalInputs X)
    (hg3 : X.genus = 3) (hnh : X.nonhyperelliptic) :
    18 * E.hF = 2 * E.Ind + 2 * Dthick X - E.S := by
  linarith [E.chi_finite, E.chi_arch, E.chi_degree]

end ArithCoh.Parshin
