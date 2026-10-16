# Checked full-fibre cohomology finiteness over the actual residue field

Date: 2026-10-16. Parent: `088daa63fa94848768a99a6f2a9876f6a0265bee`, existing `codex/faltings-branch`.

## New checked result

`verticalFibre_cohomology_finite_over_residueField` in `FibreResidueCohomologyFiniteCore` proves

`Module.Finite (kappaV v) (HR (residueFieldAction C v) M q)`

for every natural degree `q`, where `M` is a module sheaf on the actual full scheme-theoretic vertical fibre and is supplied with a genuine line-bundle atlas on a finite affine cover. The other hypotheses are a number field `K`, `ProjectiveFlatRelativeCurve K`, and a height-one prime `v` of its ring of integers.

Thus H0 and H1 are finite-dimensional over the actual residue field for these inputs. **H0/H1 finiteness is a conclusion, not an assumed field.** Earlier checkpoint prose saying this full-fibre finiteness input remains missing is superseded for this precise line-atlas scope. The finite affine atlas remains explicit geometric input; no atlas-existence theorem is added.

## How the checked proof connects the existing results

1. Derive properness of the fibre structure map by base change from `C.proper`, and derive fibre separatedness.
2. Use the existing full-fibre projective pushforward finite-presentation theorem with the supplied line atlas.
3. Apply the checked all-degree projective finite-cohomology endpoint over the ring of integers.
4. Transport through the checked closed-immersion linear equivalence to the actual fibre cohomology carrier, retaining its native ring-of-integers action.
5. Compare that action with the actual residue-field action using `residueScalar_compat`. Establish the local scalar tower and apply `Module.Finite.of_restrictScalars_finite`.

No second global ring-of-integers algebra structure on the residue field is installed. The result uses genuine cohomology in every degree; it does not erase H1 or normalize the intrinsic constants-field degree to one.

## Validation and publication scope

One focused producer and one audit completed with exit code zero on 2026-10-16 at 17:08:26 UTC. Both compiler stderr files are empty. The audit's three reports cover the new theorem plus the retained scalar-compatibility and projective-finiteness endpoints; each uses only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The new source and all 14 accepted artifact hashes were rechecked. The exact checked/audit project-source closure has 137 sources: the two new Lean files are added, and the other 135 already match the parent byte-for-byte. No donor, aggregate, or compatibility facade changes are included.

See the [compact checked receipt](../../verification/faltings-fibre-residue-finiteness-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-fibre-residue-finiteness-20261016/MuseFibreResidueFinitenessAudit.log). This checkpoint joins the previously checked Main projective-finiteness endpoint to the integrated Muse scalar/transport construction. It is a new checked adapter, not a claim that the entire Muse branch has been merged or built.

## Remaining gaps

All-degree finiteness does not imply vanishing in degrees `q >= 2`. The complete `FibreCohomologyFiniteness` package still needs `H2plus_vanish`; its H0/H1-finiteness field is now obtainable directly from this theorem for the stated atlas inputs. The current two-affine vanishing route still encounters eight missing official Mayer–Vietoris families and previously quarantined archives; this packet performs no acquisition or extraction.

The actual individual-component geometry already exists, but its separate literal cohomology/scalar attachment and finite H0/H1 endpoint are not established by this full-fibre theorem. Individual-component Euler and cycle-length/residue-degree work, native insertion/exact rows, geometric curve RR/adjunction/intersection, actual determinant and analytic metric constructions, and full arithmetic Riemann–Roch remain open. The prior `IntegralLinesOmegaSq` compatibility facade remains explicitly uncompiled. No whole-branch build or CI pass is claimed.
