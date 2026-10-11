import RequestProject.Faltings.Calculus.ForwardOriginalHorizontalAffineFinite

/-!
# Faltings 1984 forward §2 — source-specific narrow verification driver

Only a CHECK DRIVER. This file has not been run under pinned
Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Run a single focused file within 280 seconds; do not trigger the root
multi-thousand-task build or Actions under the exhausted minute budget.
These checks do not imply Faltings RR, Noether or a metric isometry.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontalGlobalBaseRingHom
#check ArithCoh.Faltings.Calculus.originalHorizontalGlobalBaseRingHom_finite
#check ArithCoh.Faltings.Calculus.originalHorizontalGlobalSectionsAlgebra
#check ArithCoh.Faltings.Calculus.originalHorizontalGlobalSections_moduleFinite
#check ArithCoh.Faltings.Calculus.originalHorizontal_globalAffineIso
#check ArithCoh.Faltings.Calculus.originalHorizontal_globalAffinePresentation_naturality
#check ArithCoh.Faltings.Calculus.originalHorizontal_globalVerticalTensor_finite
#check ArithCoh.Faltings.Calculus.originalHorizontal_globalVerticalTensor_ker

#print axioms ArithCoh.Faltings.Calculus.originalHorizontalGlobalBaseRingHom
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalGlobalBaseRingHom_finite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalGlobalSectionsAlgebra
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalGlobalSections_moduleFinite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_globalAffineIso
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_globalAffinePresentation_naturality
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_globalVerticalTensor_finite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_globalVerticalTensor_ker
