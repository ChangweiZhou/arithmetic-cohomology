# Checked original-component cohomology over the arithmetic base residue field

Date: 2026-10-16. Parent: `b045e92cffd5d7387f9bd75a4a16631500213d37`, existing `codex/faltings-branch`.

## New checked result

`originalVerticalComponent_cohomology_finite_over_baseResidueField` in `OriginalComponentCohomologyFiniteCore` proves

`Module.Finite (kappaV v) (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q)`

for every natural degree `q`. This is cohomology on the **literal original vertical component**, for any module sheaf `L` supplied with genuine `LocallyRankOne L`. The other inputs are a number field `K`, `ProjectiveFlatRelativeCurve K`, the original height-one point `x` with stalk ring Krull dimension one, a height-one base prime `v`, and the vertical equation `hx : C.f x = originalFiniteBasePrime v`.

H0 and H1 are therefore finite-dimensional over the actual arithmetic base residue field κ(v). No cohomology-finiteness, finite-affine-atlas, finite-function-field, or higher-vanishing premise is added. The earlier register's individual-component H0/H1-finiteness gap is closed **over κ(v), for these genuine locally rank-one sheaves**. The theorem supplies the actual component cohomology and base-scalar attachment needed for that conclusion; later Euler and intrinsic-constant-field comparisons still require separate work.

## Checked construction

The existing `originalVerticalComponent_anyLine_pushforward_isFinitePresentation` endpoint obtains finite presentation from local rank one through its compactness/local-frame construction; an atlas is not assumed by this theorem. The checked projective finite-cohomology endpoint gives finite generation over the ring of integers in every degree. The actual component's closed projective immersion transports that result to its genuine cohomology with the native ring-of-integers action.

The original component's over-base equation and `baseHom_comp` compare that action with its actual κ(v)-action through `residueReductionMap`. A local scalar tower and `Module.Finite.of_restrictScalars_finite` give the stated result. No second global algebra structure is installed, and H1 is retained.

## Keep the three field roles distinct

- **κ(v):** the arithmetic base residue field. This is the coefficient field of the theorem just checked.
- **κ(x):** the generic-point residue field of the component, serving as its function field. It is not treated as a finite constant field, and no finite-cardinality or finite-extension hypothesis on this function field is introduced.
- **Γ(D, O_D):** the intrinsic global constants of the component. Its field structure, finite extension of κ(v), induced cohomology action, and dimension/degree-weight comparison still need their own bridge. No identification with the algebraic constants inside κ(x) is made here.

These roles must not be conflated. In particular, the intrinsic constant-field extension degree must be retained in future comparisons; it is not normalized to one.

## Validation and remaining gaps

The focused producer and its audit passed on the first attempt, completing on 2026-10-16 at 17:17:45 UTC. Both compiler exits are zero and both compiler stderr files are empty. Three axiom reports cover the new theorem and the retained component finite-presentation/projective-finiteness endpoints; each uses only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The exact producer, audit, compiler/setup evidence and all 14 accepted artifact hashes were rechecked. The 148-source checked/audit closure has 146 sources already byte-identical to the parent; only the new producer and audit are added.

See the [compact checked receipt](../../verification/faltings-original-component-finiteness-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-original-component-finiteness-20261016/OriginalComponentCohomologyFiniteAudit.log). No donor, aggregate, or compatibility-facade changes are included.

Higher-cohomology vanishing, the intrinsic-constant-field bridge and extension-degree comparison, Euler, cycle-length/residue-degree, native insertion/exact rows, geometric curve RR/adjunction/intersection, actual determinant and analytic metric constructions, and full arithmetic Riemann–Roch remain open. All-degree finite generation does not imply vanishing. The existing blocked two-affine vanishing route remains excluded. The earlier `IntegralLinesOmegaSq` compatibility facade remains explicitly uncompiled. No whole-branch build or CI pass is claimed.
