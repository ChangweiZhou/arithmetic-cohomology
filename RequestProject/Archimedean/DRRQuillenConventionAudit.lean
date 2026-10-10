import RequestProject.Archimedean.DeligneConstantMetric_Lemma3
import RequestProject.Archimedean.ConstructedSpectralMetricCandidate

/-!
P1: explicitly audit inverse-square-root Quillen norm on the
cohomological determinant orientation λ=det(H0) ⊗ det(H1)^(-1).
This is a scalar/modeled-line sign regression, not GAGA or Quillen
metric geometry. The h0 cancellation is conditional on separately
proved L2 and spectral area-scaling laws.
-/

#check @ArithCoh.Archimedean.HeatZetaBridge.zetaScaledNorm
#check @ArithCoh.Archimedean.HeatZetaBridge.zetaDualScaledNorm
#check @ArithCoh.Archimedean.HeatZetaBridge.zetaScaled_isometry_iff_log_ratio
#check @ArithCoh.Archimedean.DeligneConstantMetric.rrMetric_quillen_analytic
#check @ArithCoh.Archimedean.DeligneConstantMetric.quillen_inverse_torsion_scaling_cancel_h0
#check @ArithCoh.Archimedean.DeligneConstantMetric.quillen_dual_orientation_scaling_retains_h0
#check @ArithCoh.Archimedean.constructedSpectralMetricCandidate_eq_inverseTorsionNorm

#print axioms ArithCoh.Archimedean.HeatZetaBridge.zetaScaled_isometry_iff_log_ratio
#print axioms ArithCoh.Archimedean.DeligneConstantMetric.rrMetric_quillen_analytic
#print axioms ArithCoh.Archimedean.DeligneConstantMetric.quillen_inverse_torsion_scaling_cancel_h0
#print axioms ArithCoh.Archimedean.DeligneConstantMetric.quillen_dual_orientation_scaling_retains_h0
#print axioms ArithCoh.Archimedean.constructedSpectralMetricCandidate_eq_inverseTorsionNorm
