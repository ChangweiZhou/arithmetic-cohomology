module

public import RequestProject.Mumford.MumfordTwoTorsion_Defect
public import RequestProject.Mumford.MumfordTwoTorsion_TwoPrimary
public import RequestProject.Mumford.MumfordTwoTorsion_DePower
public import RequestProject.Mumford.MumfordFiniteOrder

/-!
# The integral issue at 2: assembly

This is the assembly file for the 2-torsion analysis (auditor item 3,
roadmap decision C). It imports the three lemma files:
- `MumfordTwoTorsion_Defect`: the comparison defect is 2-torsion;
- `MumfordTwoTorsion_TwoPrimary`: the 2-primary obstruction;
- `MumfordTwoTorsion_DePower`: Bézout de-powering + the odd datum.

and states the main theorem: the exact integral Mumford isomorphism with
the 2-torsion removed.

## What is proved vs assumed

Proved: the defect is 2-torsion; exactness iff defect trivial; principal
powers repackage as `MumfordPoweredData`; 2-primary + odd ⇒ `T` principal
with an explicit Bézout generator.

Assumed (named, never `sorry`): `OddMumfordDatum` — the odd-exponent powered
Mumford comparison. `MumfordPoweredData` (Mumford 1977) remains M3's input.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder
open ArithCoh.Mumford.MumfordTwoTorsion

namespace ArithCoh.Mumford.MumfordTwoTorsion

variable {K : Type*} [Field K] [NumberField K]

/-- **Exact integral Mumford isomorphism (2-torsion removed).** From 2-primary
    data and the odd datum, the Mumford difference is principal with an
    EXPLICIT nonzero Bézout generator — the integral Mumford isomorphism at
    the lattice level, with no 2-ambiguity remaining.

    This is the main theorem of the 2-torsion analysis: it chains the
    2-primary isolation (`MumfordTwoPrimary`) with Bézout de-powering
    (`mumfordDifference_principal_of_twoprimary_odd`) via the named odd
    datum (`OddMumfordDatum`). -/
theorem mumfordDifference_exact_of_odd (I0 P D : DetLattice K)
    (h2 : MumfordTwoPrimary I0 P D) (hodd : OddMumfordDatum I0 P D) :
    ∃ b : K, b ≠ 0 ∧ (mumfordDifference I0 P D).ideal
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ b := by
  obtain ⟨a, b₁, hb₁, h2⟩ := h2
  refine ⟨coprimeScalar (2 ^ a) hodd.N b₁ hodd.b,
    coprimeScalar_ne_zero (2 ^ a) hodd.N hb₁ hodd.hb, ?_⟩
  exact mumfordDifference_principal_of_twoprimary_odd I0 P D a b₁ hb₁ h2
    hodd.N hodd.hN hodd.b hodd.hb hodd.powered

end ArithCoh.Mumford.MumfordTwoTorsion
