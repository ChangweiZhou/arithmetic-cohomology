import RequestProject.Faltings.Elliptic.ModularEta
import RequestProject.Faltings.Elliptic.ModularDelta
import RequestProject.Faltings.Elliptic.ModularThetaNorm
import RequestProject.Faltings.Elliptic.ModularThetaNull
import RequestProject.Faltings.Elliptic.ModularEigen
import RequestProject.Faltings.Elliptic.ModularEigenMeasure

/-! Axiom audit for milestone M20a (E lane: E01 modular half, E02, E06).
Not a `module`: `#print axioms` is not allowed in module files. -/

open ArithCoh.Faltings.Elliptic

-- E01 (modular half): η, ‖η‖, ‖Δ‖, ‖θ‖
#print axioms faltingsEllipticEta_add_one
#print axioms faltingsEllipticEta_neg_inv
#print axioms faltingsEllipticEtaNorm_smul
#print axioms faltingsEllipticDeltaNorm_smul
#print axioms faltingsEllipticThetaNorm_eq_thetaNorm
#print axioms faltingsEllipticThetaNorm_inversion
#print axioms faltingsEllipticThetaNorm_add_two
#print axioms faltingsEllipticThetaNorm_add_one_half
#print axioms faltingsEllipticThetaNorm_add_one
#print axioms faltingsEllipticThetaNorm_add_tau

-- E02: Δ = η²⁴ ∈ S₁₂(SL(2,ℤ)), normalization, uniqueness
#print axioms faltingsEllipticDelta_eq
#print axioms faltingsEllipticDelta_slash
#print axioms faltingsEllipticDeltaCusp
#print axioms faltingsEllipticDelta_tendsto_div_q
#print axioms faltingsEllipticCuspForm_eq_smul_delta
#print axioms faltingsEllipticCuspForm_rank_eq_one

-- E06: theta-null identities and the eigenbasis
#print axioms faltingsElliptic_jacobi_thetaNull
#print axioms faltingsElliptic_thetaNull_identity
#print axioms faltingsElliptic_jacobi_thetaPrime
#print axioms faltingsElliptic_thetaPrime_identity
#print axioms faltingsEllipticEigenfunction_add_one
#print axioms faltingsEllipticEigenfunction_add_tau
#print axioms faltingsEllipticEigenfunction_laplacian
#print axioms faltingsEllipticEigenfunction_eq_mFourier
#print axioms faltingsEllipticEigenBasis
#print axioms faltingsEllipticEigenBasis_apply
#print axioms faltingsElliptic_integral_parallelogram
#print axioms faltingsEllipticEigenfunction_orthonormal
#print axioms faltingsElliptic_integral_parallelogram_eq_torus
