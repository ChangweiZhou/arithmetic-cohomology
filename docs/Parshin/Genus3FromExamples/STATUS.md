# October 8 example-derived notes: proof scope

The preceding mixed-network iteration was published first at `2337437`, as
requested. This iteration began only after that publication. All new work uses
the shared `codex/parshin-ramification` checkout.

## Lean results

- `HeightBudget`: the exact critical condition `m ≤ 25r`, the strict height
  margin retaining both comparison errors, and monotonicity of the pencil
  slope on `t<n`. For the fixed pencil the margin is `4H/3`, and the three
  sample slopes are `5/13`, `43/108`, `7/3`. The independent boundary-height
  lower bound and the correlated comparison identities remain premises.
- `WeightedRR`: every individual RR equality gives the corrected weighted
  packet identity. Total weight `-6` yields `7W-5D` for any finite root set.
  Changing the distribution with fixed total cannot improve that corrected
  scalar. Invariance under a transitive permutation action forces constant
  weights. No geometric monodromy action or nonuniform determinant descent
  is constructed here.
- `KummerGluing`: for `n=gr`, `m=gs`, `g,r>0` and coprime `r,s`, the existing
  full floor-sum index equals `g` times the coprime branch floor-sum index
  plus `choose(g,2)rs`. The `(4,2)`, `(6,4)`, `(8,6)` examples are proved.
  This arithmetic identity does not identify the last summand with the
  length of an actual CRT gluing cokernel. The binomial factorization,
  resultants and branch-normalization/cokernel identification remain open.
- `HorizontalDifferences`: the actual repeatedly twisted sheaves from the
  integral insertion package have squared second difference equal to the
  squared normal norm line, in both positive and negative directions and at
  the center. Their positive and negative third differences vanish in the
  Picard group. These are integral Picard equalities; neither canonical
  determinant-line isomorphisms nor metric isometries are asserted.
- `SignExamples`: an actual three-vertex, two-parallel-edge-and-tail network
  supplies a solved unit Poisson system and hence actual effective resistance.
  Its theta and edge-integral tau yield `epsilon=10x/9+5y/3`. Compared with the
  already proved loop-and-tail network, lengths `x=5,y=3` and `x=10,y=3`
  respectively give costs `-20/27` and `65/54`. The scalar cost-bound and
  threshold consumers explicitly require residual estimates; they do not
  prove those estimates for arbitrary stable graphs.

## Exact graph diagnostics and the remaining universal theorem

The referenced `genus3_graph_bound_certificate.py` was not among the supplied
files. `verify_core_certificates.py` independently regenerates the calculation
from explicit labelled graphs. It enumerates 41 non-smooth stable genus-three
types with distribution `2,5,9,12,8,5`, and reduces them to 19 one-vertex cases
and 22 cases in seven loopless, bridgeless cores. For each core it computes
the spanning-tree and two-forest polynomials and checks the candidate
grounded Green inverse by actual matrix multiplication, with denominators
cleared. Exact polynomial division then derives `H`; its positive monomial
counts are `1,1,1,4,5,13,15`. All upper certificates pass after subtracting the
three prescribed square terms and checking the remaining coefficients.

`CORE_DIAGNOSTICS.json` contains those exact polynomials. This is an independent
Python/SymPy diagnostic, **not a Lean proof** of the universal graph theorem.
Lean still needs the exhaustive stable-graph classification, loop removal and
bridge contraction with preservation of resistance/tau/theta, and the general
connection between the forest polynomials and its constructed Poisson systems.
No assumption containing the claimed universal inequality was introduced to
masquerade as a proof of that inequality.

The user-supplied arithmetic verifier passed. `INPUTS.json` records the exact
attachment hashes. The previous mixed-graph verifier is unchanged from its
published copy and was not reclassified as new proof evidence.

## M12 priority

The M12 advance is documented in
`../PrymFixedModelRealization/M12_AFFINE_STATUS.md`. The actual variable-parameter
affine charts and their flat scheme projections are proved. Global gluing,
stability and direct-image realization remain open. Neither M12 completion nor
an unconditional arithmetic BMY inequality is claimed.

Final checks: 171 declarations in seven implementation modules
passed exhaustive kernel/transitive-axiom audit (the standard three
axioms only). The frozen shared full build passed 9,667 jobs and the
static source guard passed 1,641 files. All proof/config
and compiler-chain hashes remained unchanged. These checks certify the
stated partial proof scope, not the remaining universal/global producers.

Publication scope: the full-build receipt remains frozen at its recorded
source inventory. The publication parent adds 35 disjoint Archimedean
Lean files, checked against their upstream focused receipts and the
post-integration static guard (1,676 files). These added modules were
not included in the preceding local full build; see PUBLICATION.json.
