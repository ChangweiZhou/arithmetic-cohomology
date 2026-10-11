# Faltings 1984 — first forward sweep from §1 into §2 (2026-10-11)

**Working branch**: `codex/faltings-branch`, retained throughout; no merge
to `main`. This is the first **forward** pass after the conditional
backward chain §6 Noether → §5 Hodge → §4 RR → §3 determinant metrics →
§2 Arakelov → §1 geometry was written.

**Verification status**: Newly committed Lean SOURCE DRAFTS only. No
`lake`/`lean` is available in this runtime; no GitHub Actions runs were
requested (Actions minutes had been exhausted). None of these new
declarations is represented as compiler/kernel verified. Static source
checks find no standalone `sorry`, `admit`, or custom `axiom` declarations
in the newly written implementation modules. Imports into the Faltings
umbrella remain UNCHANGED.

## Exactly what moved from abstract conditional inputs to real geometry

The reverse §2 proof required a finite table of pairwise Cartier
intersection multiplicities, symmetry, archimedean contributions and
generic degrees. The first forward pass now starts with **actual
projective-flat arithmetic geometry**:

- `C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K` contains a
  genuine scheme `X`, morphism `f : X → Spec(𝓞 K)`, closed projective
  embedding and flatness. Properness follows from the embedding.
- For each actual chosen intersection point `x : X`, the local ring is
  literally `A_x = X.presheaf.stalk x`.
- For actual local Cartier equations `f_p, f_q ∈ A_x`, the finite
  intersection coefficient is constructed, NOT postulated:
  `Module.length A_x (A_x/(f_p,f_q))`. It is an `ℕ∞` until proper
  finite-length intersection has been established.
- The named producer `schemeCartierMultiplicity` takes `toNat`
  ONLY with an explicit finiteness hypothesis at **distinct**
  components. Since `toNat(⊤)=0`, dropping this hypothesis would
  invalidate the geometric interpretation.
- On the diagonal `p=q` we retain the genuinely separate
  self-intersection/adjunction input. No attempted `length A/(f,f)`
  construction (which need not have finite length) is used.

The producer reuses, rather than re-proves, the existing checked local
`finiteCartierIntersectionAt_swap`,
`finiteCartierIntersectionLength_unit_left/right`, and
`finiteCartierIntersectionLength_mul_left` based on the actual
restriction quotient exact sequence.

**New conditional/forward conclusions** (all are derived from those
local input objects rather than passed as fields):

1. Symmetry of the constructed quotient-length multiplicities.
2. Invariance of local intersection coefficients and the resulting
   finite/Green Arakelov pairing under multiplication of BOTH Cartier
   equations by actual stalk units.
3. Additivity
   `length A/(f*g,d) = length A/(f,d) + length A/(g,d)`
   under the necessary assumption that g is regular mod d.
4. Additivity of the finite arithmetic intersection sums with
   appropriately normalized residue weights.
5. Exact comparison with the reverse `Finsupp`-based arithmetic
   pairing on any finitely supported height-one Weil chart, given only
   local kernel/generic degree identifications ON those finite supports.

## IMPORTANT source correction: residue extension degree

A preliminary forward base-prime kernel was built as
`length_{A_x} A_x/(f,g) * log #κ(v)`, with v=f(x) in Spec(𝓞 K).
That expression is NOT the original arithmetic local contribution
for arbitrary closed surface points x: it omits the residue degree
`[κ(x):κ(v)]`. This was identified and corrected in the SAME iteration.
The preliminary base-prime producers have explicit cautionary comments;
do not count them as the general arithmetic pairing.

The source-correct construction is now:

```
κ(x) := A_x / maximalIdeal(A_x)
m_x(f,g) := length_{A_x} A_x/(f,g)
local finite contribution := m_x(f,g) * log #κ(x).
```

`ForwardResidueCorrectedCartier.lean` builds `surfacePointResidueCard`
from the ACTUAL scheme stalk and uses this weight for finite pair
intersections. It proves symmetry, real/complex-place Green extension,
local Cartier-frame invariance, and the arithmetic finite sum
additivity. Finite residue fields and proper finite quotient length are
EXPLICIT geometric hypotheses when their meanings matter.

To express the result in terms of the original base place, let
`f_x=[κ(x):κ(v)]`. The preceding finite-field identity is

```
#κ(x) = (#κ(v)) ^ f_x.
```

`ForwardResidueBaseComparison.lean` derives the correct `f_x`-weighted
logarithmic equality conditionally on this CARDINALITY relation. It
also proves the old base-prime-weighted kernel coincides with the
source-correct residue kernel precisely under the stated
residue-degree-one cardinality equality. The residue-extension
identification from the actual map of residue fields remains a
specific forward geometry/finite-field obligation, not a theorem
silently imported from a cited authority.

The **authoritative general connection** is
`ForwardResidueReverseGlue.lean` and its theorem
`originalSurface_residue_forward_reverse_glue`, rather than the
earlier preliminary `ForwardReverseS2Glue`.

## File ledger

| Forward file | Concrete role |
| --- | --- |
| `ForwardLocalCartierProducer.lean` | Actual stalk quotient length, proper-length conversion, quotient symmetry and local-unit changes |
| `ForwardLocalCartierAdditivity.lean` | Scheme-stalk Cartier product exactness and weighted finite additivity |
| `ForwardOriginalBaseNormalization.lean` | Construct base ideal from actual f(x), preliminary base-weighted model only |
| `ForwardResidueCorrectedCartier.lean` | Correct geometric residue-field-weighted intersection, symmetry, additivity, unit invariance |
| `ForwardResidueBaseComparison.lean` | Exact residue extension degree correction, degree-one equivalence of preliminary formula |
| `ForwardResidueReverseGlue.lean` | Source-correct finite chart meeting with reverse §1 height-one Weil pairing |
| `ForwardLocalCartierAudit.lean` | Narrow preliminary/geometry import and axiom-print driver |
| `ForwardResidueCorrectedAudit.lean` | Narrow source-correct residue, degree and frame audit |
| `ForwardResidueReverseGlueAudit.lean` | Isolated forward/reverse final connection audit |

The previous `ForwardReverseS2Glue.lean` is a base-weighted
PRELIMINARY comparison and is documented as limited in the general
residue-degree case. Do not use it to assert full original geometry.

## Exact first missing mathematical steps

**F1 (immediate)**: Starting from the actual arithmetic scheme,
construct the Cartier local equations for each original
codimension-one divisor on regular charts, prove finite support of
all proper closed intersection points, and prove the local stalk is
Noetherian with the intersection quotient zero-dimensional.
A CONCURRENT same-branch producer now derives finite length from
these hypotheses (see below), so a separate naked `hFinite`
input is no longer the central frontier. Do not replace the
remaining genuine geometric conditions with arbitrary numbers.

**F2**: Show the actual morphism on finite residue fields
`κ(v) → κ(x)` is a finite extension and derive its cardinal
power `#κ(x)=(#κ(v))^[κ(x):κ(v)]`; then all finite terms
are normalized in the base place convention.

**F3**: Construct actual *diagonal* self-intersections from
adjunction/moving and diagonal Green residue, prove global
support/refinement/presentation coherence and the ordinary
principal-divisor identity for all `K(X)×`, not only base scalars.

**F4**: Use this genuine Arakelov pairing and determinant line
metrics to instantiate the conditional §3 Theorem 1(iii) insertion
isometry, then the §4 RR induction. The forward sweep must not
claim §4 or §6 finished while these are missing.

## Verification gate (no broad build)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardLocalCartierProducer.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardLocalCartierAdditivity.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalBaseNormalization.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardLocalCartierAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueCorrectedCartier.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueBaseComparison.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueCorrectedAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueReverseGlue.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueReverseGlueAudit.lean
```

Run kernel axiom checks from the narrow audit files and the repository's
source gate before accepting/merging. Until then this is mathematical
source work, NOT confirmed Lean compilation. Avoid rerunning the
multi-thousand-import root just for a local step.


## Concurrent same-branch forward progress identified before closeout

During the same shared-branch iteration, another agent committed
`FiniteCartierIntersectionArtinian.lean` and
`ForwardResidueIsolatedIntersection.lean`
(commit `5bd702f2` for the second producer). These did NOT modify or
overwrite the present forward files. They complement rather than
duplicate the corrected residue-weighted construction:

- `finiteCartierIntersectionLength_ne_top_of_zeroDim` takes the
  original local algebra A, proves that a NOETHERIAN quotient
  A/(f,g) of Krull dimension zero is Artinian, and derives
  `Module.length A (A/(f,g)) != ⊤`. It does NOT assume finiteness
  of length as a premise.
- `schemeFiniteResidueIntersection_mul_left_of_zeroDim` attaches
  that exact finiteness producer to the **actual residue-cardinality
  weighted** finite arithmetic additivity theorem.
- `originalSurface_residue_forward_reverse_glue_of_zeroDim`
  similarly discharges the former `hFinite` premise on the general
  corrected Weil/Cartier forward–reverse chart join.

The new mathematical frontier is therefore more precise:
**construct the regular Noetherian original-surface stalks and the
zero-dimensional quotient for a genuinely PROPER meeting of two
distinct Cartier divisors**. A generic projective-flat model or
just `p != q` does NOT supply that by itself. The actual source
residue-degree comparison, self-adjunction and Green metric remain.

Both concurrent files are likewise WIP source: no independently
observed Lean compilation or kernel-axiom receipt at this checkpoint.
