# Nonacyclic integral geometric insertion for DRR — 2026-10-08

This iteration extends the earlier H¹-acyclic geometric insertion construction.
It constructs actual integral insertion maps while retaining the entire kernel
and middle H¹, including torsion. It does not prove the complete DRR theorem.

## Mathematical construction

Start with an actual degreewise short exact sequence of ambient two-term
complexes A → B → C, and an actual finite projective model M → A. Let Q be the
actual kernel of the quotient differential. Assume Q is finite projective
and the full integral quotient H¹ vanishes. No kernel or middle H¹ vanishing,
projectivity, torsion-freeness or rank hypothesis is imposed.

Projective lifting constructs a quotient-cycle lift into B⁰, its actual
extension block in A¹, and a lift of its class to M¹. The class lives in the
full integral cokernel. An integral boundary correction produces an adjusted
quotient lift which commutes with the original augmentation.

The compatible middle complex is

    M⁰ × Q → M¹,  (a,q) ↦ d_M(a) + l(q).

Its augmentation to the original B uses the original ambient injection and
the corrected actual quotient-cycle lift. Bijectivity on its actual kernel
and full integral cokernel is proved by element chases. The resulting finite
model is not reconstructed from ranks or supplied cohomology isomorphisms.

The actual finite short exact sequence has M on the left and Q → 0 on the
right. Both original ambient augmentation triangles commute strictly. Its
snake connecting map is the class of l(q), and this class transports to the
original ambient snake connecting map. The extension is not set to zero.

The existing actual row determinants produce insertion on the compatible
finite model, with the degree-one dual and graded sign retained. The existing
normalized cone comparison transports this map to any independently chosen
finite middle model. The target-model change triangle is proved as equality
of integral line maps.

## Geometric producer

Actual projective Čech rows are constructed from a genuine short exact
module-sheaf sequence. The kernel's quasicoherence supplies local quotient
lifts on affine standard intersections. Exactness in the cycle row is proved
by lifting a quotient cycle and correcting its actual degree-two obstruction,
using kernel H² vanishing. Surjectivity on cycles is a conclusion.

For a projective flat arithmetic curve C, a locally rank-one N and an effective
relative Cartier divisor D finite flat over the base, the producer applies
to the genuine restriction unit sequence and its actual closed-immersion
pushforward to C's fixed projective embedding. Kernel H² vanishing is derived
from curve amplitude. Quotient H¹ vanishing, finiteness and projectivity come
from finite-flat support and the actual Čech/sheaf cohomology comparisons.

No genus hypothesis appears. The ambient producer applies to projective flat
arithmetic curves; the original arithmetic S6 frontend uses the existing lci
curve structure.

The resulting injection and quotient chain maps are proved equal to the
original S6 source maps induced by the geometric kernel inclusion and
restriction unit. The frontend uses exactly the original chosen arithmetic
S6 models and their original integral determinant data.

The quotient determinant coordinates are pulled back from actual H⁰ on D
through its genuine integral module equivalence. Canonical lattice transport
proves literal equality with the divisor determinant lattice, with no scalar
chosen from a Picard-class equality.

Two actual geometric insertions, for N and the structure sheaf, construct a
fixed-embedding negative horizontal cross-effect by genuine dual evaluation
and tensor cancellation. Its target is the inverse normalized quotient
line. The ordinary tensor cancellation retains the supplied insertion signs.

## Precise boundaries

These constructions use the given projective embedding and a chosen actual
finite kernel model. Target-model coherence is proved. Source-model/lift
choice independence, changes of embedding, agreement with the earlier
acyclic geometric map, iterated geometric divisor coherence and complete
graded-functor compatibility require further comparison proofs.

The connecting-map result is for the actual ambient snake map. Identification
with the separately defined derived sheaf Ext connecting map is not asserted.
The maps are built from the original ambient sheaf cochains, not an arbitrary
cohomology realization.

The geometric divisor scope is horizontal finite-flat Cartier support; vertical
divisor insertion is not covered by this producer.

No global Mumford normalization, global-to-local node determinant comparison,
analytic torsion or Quillen isometry, complete DRR/Noether arithmetic formula,
or arithmetic BMY upper estimate is asserted.

## Verification

Final exact source hashes, kernel declaration counts, standard-axiom audit,
compiler chain and focused build receipt are recorded alongside this handoff.
The gate audits all public/private/generated declarations of the new modules
and scans the local import closure for forbidden proof placeholders. The focused gate is separate from the shared full integration gate below;
the earlier full-tree build covered its own older source snapshot.

## Next comparison to construct

The first remaining choice comparison is the equality between insertion maps
constructed using two genuine finite kernel models over the same ambient
Čech complex. A normalized comparison of the middle complexes alone does not
prove this equality: the induced map must also commute with the kernel and
quotient augmentation maps, and its determinant transport must respect the
short-exact-sequence insertion normalization. This is a comparison proof, not
a new assumption that the insertions coincide. Auxiliary projective lift
choices must be included in the same proof.

For the analytic handoff, the new input is the actual integral map
`arithmeticInsertion` and its horizontal inverse quotient cross-effect.
Scalar extension of these integral maps can reuse the existing tensor and S6
comparison machinery. Identification with the analytic determinant map must
be proved for these maps; extending scalars does not establish a Hermitian or
Quillen isometry. Integral cokernel torsion, degree-one duals, the insertion
crossing sign and the normalized cone transport remain explicit.

## Exact public entrypoints

- `ArithCoh.DRR.InsertionMaps.ExtensionModel.toMiddle_isQuasiIso`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.finiteExtension_connecting`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_injection`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.augmentation_projection`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.connecting_square`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.insertionToModel_targetChange`
- `ArithCoh.DRR.InsertionMaps.ProjectiveCech.smartExact`
- `ArithCoh.DRR.Divisor.curveInsertionExact`
- `ArithCoh.DRR.Divisor.curveInsertionExact_injection`
- `ArithCoh.DRR.Divisor.curveInsertionExact_projection`
- `ArithCoh.DRR.Divisor.curveInsertionMiddleModel`
- `ArithCoh.DRR.Divisor.curveInsertionToModel_targetChange`
- `ArithCoh.DRR.Divisor.arithmeticInsertion`
- `ArithCoh.DRR.Divisor.arithmeticNegativeInsertionCrossEffect`

The exhaustive focused gate passed: **197 kernel-checked declarations across 10 implementation modules**, 8484 focused Lake jobs, and 459 local Lean import-closure files scanned. Only `propext`, `Classical.choice` and `Quot.sound` occur. Counts include private/generated declarations, not just named theorems.

The shared full integration gate passed: **9784 Lake jobs**, with all **1772 local Lean source hashes** and the source inventory/configuration/compiler chain unchanged. Its exact snapshot starts at HEAD `6c9d10862de99178f07a388d19626c5cd263baea` plus the eleven then-untracked DRR source/audit files. The other chat's published VIII–X package is included in that snapshot. This full gate does not replace either package's separate exhaustive declaration audit.

The strict source scan passed for all **1758 configured `RequestProject.+` library sources**. Four existing `sorry` placeholders remain in the tracked exploratory files `Probes/P1.lean` and `Probes/P2.lean`, outside the configured Lake target and not imported by its sources. Those files are included in the unchanged hash inventory, but are not certified proofs. The outside-target findings are preserved explicitly in the receipt.

Both gates used one thread per compiler and the existing shared two-process pool. Exact receipt: `DRR_NONACYCLIC_GEOMETRIC_INSERTION_HANDOFF_2026-10-08.verification.json`; unchanged logs: `DRR_NONACYCLIC_GEOMETRIC_INSERTION_HANDOFF_2026-10-08.focused-check.txt` and `DRR_NONACYCLIC_GEOMETRIC_INSERTION_HANDOFF_2026-10-08.full-build.txt`.

## Concurrent analytic integration

GitHub advanced during the original shared integration gate. The DRR source checkpoint `07b2e480996f89906404235f90e566db8bd00e64` was merged without conflicts with analytic checkpoint `893d86ddd66869fcae8cf3825774619434747dc6`, preserving both as parents of `e65c0043534eb1e57d2a56ff37e2bb9d432bb469`. The analytic update adds five producers and three audits for actual complex-linear Dolbeault/sheaf comparisons and a smooth coefficient metric. Its eight source hashes match its focused receipt.

The merged shared integration gate passed: **9792 Lake jobs**, all **1780 local Lean source hashes** and the inventory/config/compiler chain unchanged. The strict scan passed for all **1766 configured library sources**, with no outside-target local imports. The same four pre-existing outside-target Probes placeholders remain explicitly recorded. The original DRR 197-declaration audit/import closure remains unchanged; it was not repeated.

This extra integration gate was required by the eight newly arrived Lean files. No extra full build is required merely for the separately requested repository cleanup. The new analytic constructions do not identify the integral insertion with a Hermitian/Hodge/Quillen determinant map; that comparison and full DRR remain open.

Exact merged receipt: `DRR_NONACYCLIC_GEOMETRIC_INSERTION_HANDOFF_2026-10-08.merged-integration.verification.json`; unchanged merged log: `DRR_NONACYCLIC_GEOMETRIC_INSERTION_HANDOFF_2026-10-08.merged-full-build.txt`. The original receipts and logs above retain their original verified snapshot and exact hashes.
