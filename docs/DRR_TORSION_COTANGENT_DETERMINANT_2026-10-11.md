# DRR CP2: determinant of the actual nodal cotangent cokernel

Status: source candidate; NOT Lean-verified. The original global Mumford/Deligne comparison and its metric normalization remain open.

## Exact algebraic result

Let R be a Dedekind domain, K its fraction field, and I an ideal. The ORIGINAL exact projective presentation
  0 -> I -> R -> R/I -> 0
gives, through the existing DRR.ModuleDet.Presentation and modDet_eq,
  modDet_K(R/I) = St_K(R) * St_K(I)^(-1)
in Pic(R), without assuming I principal. The inverse ideal is the correct discriminant orientation. The original modDet_exact applied to 0 -> X -> X x Y -> Y -> 0 proves multiplicativity and a two-quotient test.

For the original local semistable node A=R[x,y]/(xy-pi), the repository's proven nodeCanonicalMap: Omega_(A/R) -> omega_(A/R), nodeDefectEquiv, and nodeResidueEquiv supply an actual R-linear equivalence
  coker(nodeCanonicalMap) ≃_R R/(pi).
The new TorsionNodeDeterminant.lean transports modDet along this actual equivalence, then applies the ideal-quotient presentation. This supplies the node's determinant class from the actual cotangent cokernel, NOT from a length-labelled formal line.

This does not show that the chosen node chart is the local model of every singularity of an original arithmetic surface, nor that the global cotangent cokernel glues to these exact local modules.

## What remains for the frozen Mumford/Deligne endpoint

1. CP1: construct the genuinely canonical smooth-generic Mumford comparison section with determinant/Deligne normalization, signs, and base-change coherence.
2. CP2: prove that the actual global cotangent-comparison complex is supported on the chosen nodes and its determinant trivialization equals the finite Finsupp discriminant divisor; then prove the orders of the SAME original Mumford section.
3. CP3-5: realize the integral Mumford comparison and all-L canonical DRR, rather than only a Picard-class consequence.
4. CP6: identify the TRUE analytic determinant/Quillen metric and Bott–Chern, Deligne, Faltings, Wentworth and 2-pi constants.

A determinant CLASS of a principal ideal is trivial, but its CANONICAL generic section has nonzero finite order and arithmetic degree. This is why the current Picard-class result cannot be substituted for the line-level Mumford isomorphism.

## Verification

No local Lean or Lake binary; git network DNS is unavailable. Both new Lean source files and #print axioms audit files are uncompiled candidates. Commands for a compatible checkout:

  lake build RequestProject.DRR.Noether.TorsionQuotientDeterminant
  lake build RequestProject.DRR.Noether.TorsionNodeDeterminant
  lake env lean RequestProject/DRR/Noether/TorsionQuotientDeterminantAudit.lean
  lake env lean RequestProject/DRR/Noether/TorsionNodeDeterminantAudit.lean

A separate exact-arithmetic Python regression for free resolutions over Z checked 12,000 finite collections of nodes, including repeated primes and varying thickness/residue degree. It checks only finite ideal orientation, not Lean or global geometry.
