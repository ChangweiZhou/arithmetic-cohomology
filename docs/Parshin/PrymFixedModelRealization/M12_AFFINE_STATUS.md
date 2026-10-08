# M12: actual variable-parameter affine charts

This advances the global-pencil task beyond the published basepoint result;
it does **not** finish M12.

The frozen polynomial remains
`f=X^4+Y^4+Z^4+X^3Y+2XYZ^2+3YZ^3+Y^3Z`, with `q=XZ-Y^2`.
On `Z=1` the new code constructs two actual coordinate rings and affine scheme
morphisms over variable parameter axes, rather than specifying a single fibre
or assuming a desired geometric conclusion in an input structure.

| Construction | Defining relation | Proved free basis |
| --- | --- | --- |
| finite parameter `s` | `f(y^2+sw,y,1)-w^2=0` | `1,y,...,y^7` over `Q[s,w]` |
| infinity parameter `r` | `f(x,y,1)-r^2(x-y^2)^2=0` | `1,x,x^2,x^3` over `Q[r,y]` |

The first polynomial is monic of degree eight in `y`, the second monic of
degree four in `x`. AdjoinRoot power bases prove module freeness and then
flatness over the actual parameter polynomial ring. Mathlib's affine scheme
criterion gives `Flat` instances for `finiteProjection` and
`infinityProjection`. The definitions and proofs work over every field `K`,
and in particular over `Q`; flatness is not a premise.

`AffineSurface` constructs ring maps from the **same** actual double-plane
surface coordinate ring used by `BasepointSurface` and its regular-pair/Rees
theorems. The associated scheme maps `finiteToSurface` and
`infinityToSurface` satisfy `Q=sw` and `w=rQ`, with all surface coordinates
identified explicitly. No replacement surface carrying the desired
conclusions as fields has been introduced.

## Remaining geometric producers

1. Construct the actual localized overlap ring equivalences (`r=s^-1`) and
   the `X=1`, `Y=1` charts, verify cocycles and scheme-level coverage, and glue
   the single morphism to `P1_Q`.
2. Identify that glued scheme with the graph/blow-up of the pencil using the
   proved regular Rees presentation, and obtain its properness from an actual
   projective construction. Mathlib has scheme gluing and general Proj
   properness; it does not already provide this concrete Rees grading and
   weighted double-plane chart adapter.
3. Prove smooth/stable fibre classification, genus three, and the 26 transverse
   nonseparating nodes for this same global morphism. The old numerical and
   polynomial calculations do not automatically produce those scheme facts.
4. Construct and identify its relative dualizing sheaf, apply actual
   cohomology/base change and identify the two direct-image bundles. The
   existing Koszul/adjunction consumers still require geometric producer
   instances; the new affine flatness results do not supply them.
5. Identify the global Petri and boundary Cartier pairs, and only then connect
   that realized family to the arithmetic/metric consumers.

The global family, the two bundle splittings, global boundary/Petri pairs and
arithmetic comparisons remain unconstructed. There is no unconditional BMY
theorem in this increment. The new flat affine projections are concrete proved
pieces of the intended family, not evidence that all of M12 is closed.
