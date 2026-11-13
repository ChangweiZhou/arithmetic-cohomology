import RequestProject.Theta.Surface.ChainJacobian
import RequestProject.Theta.Surface.FaltingsThetaPic
import RequestProject.Theta.Analytic.ThetaCurvature
import RequestProject.Theta.Analytic.ThetaCurvaturePullback
import RequestProject.Theta.Surface.AbelJacobiCurvature
import RequestProject.Theta.Surface.HarmonicConstant
import RequestProject.Theta.Surface.FaltingsThetaVanishing
import RequestProject.Theta.Surface.FaltingsDeltaGreen
import RequestProject.Theta.Analytic.DiagonalLaplacian

/-! Axiom audit for M8c, theta lane follow-up 22: the period matrix and Jacobian of `X_σ` from the
non-degenerate chain marking, the classical interface `RiemannClassical`, `‖θ‖` on `Pic_{g−1}`,
and the D02 curvature. -/

#print axioms ArithCoh.Theta.ChainMarking.IsNormalizedPeriodMatrix.isSiegel
#print axioms ArithCoh.Theta.NondegChainMarking.isSiegel
#print axioms ArithCoh.Theta.NondegChainMarking.abelJacobi_eq
#print axioms ArithCoh.Theta.NondegChainMarking.abelJacobi_change_base
#print axioms ArithCoh.Theta.NondegChainMarking.riemannConstant_unique
#print axioms ArithCoh.Theta.NondegChainMarking.RiemannClassical.change_base
#print axioms ArithCoh.Theta.NondegChainMarking.riemannConstant_change_base
#print axioms ArithCoh.Theta.NondegChainMarking.picToJac_change_base
#print axioms ArithCoh.Theta.NondegChainMarking.thetaNormPic_change_base
#print axioms ArithCoh.Theta.NondegChainMarking.thetaNormPic_eq_zero_iff
#print axioms ArithCoh.Theta.NondegChainMarking.exists_thetaNormPic_pos
#print axioms ArithCoh.Theta.xSigmaMarking
#print axioms ArithCoh.Theta.xSigmaMarking_isSiegel
#print axioms ArithCoh.Theta.laplacian_mul_affine
#print axioms ArithCoh.Theta.laplacian_thetaWeight_line
#print axioms ArithCoh.Theta.laplacian_log_thetaNorm_line
#print axioms ArithCoh.Theta.laplacian_mul_at
#print axioms ArithCoh.Theta.laplacian_im_mul_im
#print axioms ArithCoh.Theta.laplacian_log_thetaNorm_comp
#print axioms ArithCoh.Theta.NondegChainMarking.abelJacobi_chart_lift
#print axioms ArithCoh.Theta.NondegChainMarking.laplacian_log_thetaNormJac_abelJacobi
#print axioms ArithCoh.Theta.chartHarmonic_const
#print axioms ArithCoh.Theta.NondegChainMarking.formInner_normalizedBasis
#print axioms ArithCoh.Archimedean.laplacian_log_multiplicativeGreen_partition
#print axioms ArithCoh.Theta.NondegChainMarking.RiemannVanishingMult
#print axioms ArithCoh.Archimedean.laplacian_log_multiplicativeGreen_partition_pole
#print axioms ArithCoh.Theta.diagLaplacian_eq
#check @ArithCoh.Theta.NondegChainMarking.laplacian_log_thetaNormJac_abelJacobi
#check @ArithCoh.Theta.NondegChainMarking.RiemannClassical
#check @ArithCoh.Theta.laplacian_log_thetaNorm_line
#check @ArithCoh.Theta.xSigmaMarking_isSiegel
