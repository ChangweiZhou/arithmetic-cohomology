import RequestProject.Analysis.PlanarElliptic.Weyl
import RequestProject.Analysis.PlanarElliptic.C0Estimate

/-!
Axiom audit for the planar elliptic regularity lane (`ArithCoh.PlanarElliptic`).
-/

open ArithCoh.PlanarElliptic

/-- `weylLemmaPlane` has exactly the type of the theta lane's Prop. -/
example : ArithCoh.Theta.WeylLemmaPlane := weylLemmaPlane

#check @weylLemmaPlane
#check @weylLemmaPlane_unfolded
#check @exists_harmonic_ae_eq_ball
#check @abs_le_of_laplacian_bound
#check @abs_le_ball_average_add
#check @abs_circleAverage_sub_le

#print axioms weylLemmaPlane
#print axioms weylLemmaPlane_unfolded
#print axioms exists_harmonic_ae_eq_ball
#print axioms convolution_mollifier_eq_of_harmonic
#print axioms laplacian_convolution_eq_zero_of_weak
#print axioms ae_tendsto_convolution_mollifier
#print axioms abs_le_of_laplacian_bound
#print axioms abs_le_ball_average_add
#print axioms abs_circleAverage_sub_le
