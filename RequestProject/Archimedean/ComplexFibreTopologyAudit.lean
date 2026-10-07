import RequestProject.Archimedean.ComplexFibreCountability
import RequestProject.Archimedean.ComplexFibreLocalCompactness
import RequestProject.Archimedean.ComplexFibreHausdorff

/-!
Exact declaration types and named axiom closures for the six new actual-fibre
topology endpoints: affine second countability, second countability of affine
point images, the finite analytic-open affine cover, global second countability,
local compactness, and Hausdorffness.

The global endpoints use the explicit analytic topology on the unchanged
`ComplexRationalPoint` carrier. Only local compactness assumes smooth relative
dimension one of the actual generic-fibre map. Algebraic properness supplies
the finite cover and separatedness, without asserting analytic compactness.
No forms, currents, harmonic reduction, spectral cutoffs, regularization, or
Quillen comparison are concluded here.
-/

#check @ArithCoh.Archimedean.complexFibreAffinePoint_secondCountableTopology
#check @ArithCoh.Archimedean.complexFibreAffinePoint_range_secondCountableTopology
#check @ArithCoh.Archimedean.complexRationalPoint_exists_finite_affine_open_cover
#check @ArithCoh.Archimedean.complexRationalPoint_secondCountableTopology
#check @ArithCoh.Archimedean.complexRationalPoint_locallyCompactSpace
#check @ArithCoh.Archimedean.complexRationalPoint_t2Space

#print axioms ArithCoh.Archimedean.complexFibreAffinePoint_secondCountableTopology
#print axioms ArithCoh.Archimedean.complexFibreAffinePoint_range_secondCountableTopology
#print axioms ArithCoh.Archimedean.complexRationalPoint_exists_finite_affine_open_cover
#print axioms ArithCoh.Archimedean.complexRationalPoint_secondCountableTopology
#print axioms ArithCoh.Archimedean.complexRationalPoint_locallyCompactSpace
#print axioms ArithCoh.Archimedean.complexRationalPoint_t2Space
