# P1 orientation comparison: open proof obligation

No accepted P1, finite-Cech, or projective-cohomology definition has been changed.

## Verified source formulas

- The finite-Cech free resolution differential on the ordered two-element intersection has components (-restriction_to_0, +restriction_to_1), as follows from CechResolution.dK and the CechSys sign definition.
- Pinned Mathlib CategoryTheory/Sites/MayerVietorisSquare.lean defines shortComplex.f with (+restriction_to_X2, -restriction_to_X3).
- Topology/Sheaves/MayerVietoris.lean identifies X2=U and X3=V for Opens.mayerVietorisSquare U V.
- CategoryTheory/Sites/SheafCohomology/MayerVietoris.lean defines its boundary through that short exact sequence's extClass.
- Existing RequestProject/SheafCohomology/MayerVietorisNaturality.lean, H1_union_equiv_δ, sends this boundary of a section to the positive quotient class.
- PNCohomology/ExtResolution.lean defines E and Φ using the unsigned iterated extension class; CechResolution.cechClassHom uses this construction.

## What still must be proved

Construct the explicit isomorphisms from the finite-Cech summands in degrees0,1,2 to the two-open free sheaves and biproduct. Check the differential diagram, then apply the already-proved ArithCoh.SheafCoh.extClass_naturality from BaseLinear/CechNaturality.lean. Finally compare actual twist sections through PNTwist_p1_iso and the pinned linear cohomology comparison.

The opposite overlap inclusions suggest a minus sign between the two class maps, but the concrete comparison is not yet kernel-checked. Consequently this document does not assert a proved incompatibility or change the normalization. If the diagram confirms a conflict between the two prescribed positive-generator conventions, the report must give the exact comparison and the minimal convention reconciliation explicitly, rather than silently changing accepted objects.
