import RequestProject.Archimedean.AffineSectionPresentation

/-!
Exact declaration types and named axiom closures for genuine scheme-valued
complex points of affine opens, the actual section scalar algebra, the
section-evaluation topology, and the actual finite-presentation zero-locus
homeomorphism. Local finite type is explicit only where finite presentation
is used. The scalar instance is pinned to the given geometric structure map.

No affine-open overlap/gluing, manifold, one-dimensional chart, analytic
compactness, Dolbeault/current complex, or regularization is claimed here.
This generic audit deliberately does not import the arithmetic-fibre module.
-/

#check @ArithCoh.Archimedean.affineSectionScalarMap
#check @ArithCoh.Archimedean.affineSectionAlgebra
#check @ArithCoh.Archimedean.AffineSectionComplexPoint
#check @ArithCoh.Archimedean.spec_affineSectionScalarMap
#check @ArithCoh.Archimedean.AffineSchemePoint
#check @ArithCoh.Archimedean.affinePointSectionHom
#check @ArithCoh.Archimedean.spec_affinePointSectionHom
#check @ArithCoh.Archimedean.affinePointSectionHom_spec
#check @ArithCoh.Archimedean.affinePointSectionHom_eq_appTop
#check @ArithCoh.Archimedean.affinePoint_over_iff_sectionHom
#check @ArithCoh.Archimedean.affinePoint_over_iff_commutes
#check @ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint
#check @ArithCoh.Archimedean.AffineSchemePoint.ofAffineComplexPoint
#check @ArithCoh.Archimedean.AffineSchemePoint.equivAffineComplexPoint
#check @ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation
#check @ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply
#check @ArithCoh.Archimedean.AffineSchemePoint.instTopologicalSpace
#check @ArithCoh.Archimedean.AffineSchemePoint.continuous_iff
#check @ArithCoh.Archimedean.AffineSchemePoint.continuous_sectionEvaluation
#check @ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint
#check @ArithCoh.Archimedean.affineSectionScalarMap_finiteType
#check @ArithCoh.Archimedean.affineSectionScalarMap_finitePresentation
#check @ArithCoh.Archimedean.affineSection_finitePresentation
#check @ArithCoh.Archimedean.affineSectionPresentationVars
#check @ArithCoh.Archimedean.affineSectionPresentationRels
#check @ArithCoh.Archimedean.affineSectionPresentation
#check @ArithCoh.Archimedean.affineSchemePointPresentationHomeomorph
#check @ArithCoh.Archimedean.affineSchemePointPresentationHomeomorph_apply

#print axioms ArithCoh.Archimedean.affineSectionScalarMap
#print axioms ArithCoh.Archimedean.affineSectionAlgebra
#print axioms ArithCoh.Archimedean.AffineSectionComplexPoint
#print axioms ArithCoh.Archimedean.spec_affineSectionScalarMap
#print axioms ArithCoh.Archimedean.AffineSchemePoint
#print axioms ArithCoh.Archimedean.affinePointSectionHom
#print axioms ArithCoh.Archimedean.spec_affinePointSectionHom
#print axioms ArithCoh.Archimedean.affinePointSectionHom_spec
#print axioms ArithCoh.Archimedean.affinePointSectionHom_eq_appTop
#print axioms ArithCoh.Archimedean.affinePoint_over_iff_sectionHom
#print axioms ArithCoh.Archimedean.affinePoint_over_iff_commutes
#print axioms ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint
#print axioms ArithCoh.Archimedean.AffineSchemePoint.ofAffineComplexPoint
#print axioms ArithCoh.Archimedean.AffineSchemePoint.equivAffineComplexPoint
#print axioms ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation
#print axioms ArithCoh.Archimedean.AffineSchemePoint.toAffineComplexPoint_apply
#print axioms ArithCoh.Archimedean.AffineSchemePoint.instTopologicalSpace
#print axioms ArithCoh.Archimedean.AffineSchemePoint.continuous_iff
#print axioms ArithCoh.Archimedean.AffineSchemePoint.continuous_sectionEvaluation
#print axioms ArithCoh.Archimedean.AffineSchemePoint.homeomorphAffineComplexPoint
#print axioms ArithCoh.Archimedean.affineSectionScalarMap_finiteType
#print axioms ArithCoh.Archimedean.affineSectionScalarMap_finitePresentation
#print axioms ArithCoh.Archimedean.affineSection_finitePresentation
#print axioms ArithCoh.Archimedean.affineSectionPresentationVars
#print axioms ArithCoh.Archimedean.affineSectionPresentationRels
#print axioms ArithCoh.Archimedean.affineSectionPresentation
#print axioms ArithCoh.Archimedean.affineSchemePointPresentationHomeomorph
#print axioms ArithCoh.Archimedean.affineSchemePointPresentationHomeomorph_apply
