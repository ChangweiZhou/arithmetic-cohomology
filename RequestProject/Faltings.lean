import RequestProject.Faltings.RRVariation
import RequestProject.Faltings.Calculus.WeightedFibreHodge
import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import RequestProject.Faltings.WeightedProjectionBound
import RequestProject.Faltings.WeightedProjectionOperator
import RequestProject.Faltings.FinitePoissonExistence
import RequestProject.Faltings.FinitePoissonNormalization
import RequestProject.Faltings.Degenerating.PrintedSignRegression
import RequestProject.Faltings.GreenInsertion
import RequestProject.Faltings.Calculus.ReducedGreenMetricPrimitive
import RequestProject.Faltings.Calculus.ReducedGreenMetricProduct
import RequestProject.Faltings.Calculus.M5GreenFiniteMetricBridge
import RequestProject.Faltings.Calculus.RepeatedPointGreenMetric
import RequestProject.Faltings.Calculus.M5RepeatedPointMetricBridge
import RequestProject.Faltings.Calculus.DiagonalFrameCovariance
import RequestProject.Faltings.Calculus.GreenDiagonalAsymptotic
import RequestProject.Faltings.Calculus.M5ActualChartDiagonalGreen
import RequestProject.Faltings.Calculus.M5ActualChartScaleCocycle
import RequestProject.Faltings.Calculus.JKResidualBridgeDraft
import RequestProject.Faltings.Theorem2VolumeEstimate
import RequestProject.Faltings.Calculus.Section3VolumeReverse
import RequestProject.Faltings.Theorem5Positivity
import RequestProject.Faltings.Theorem8Zeta
import RequestProject.Faltings.Calculus.DivisorZetaToTheorem8
import RequestProject.Faltings.ThetaHeight
import RequestProject.Faltings.ThetaDivisorReal
import RequestProject.Faltings.JacobianReal
import RequestProject.Faltings.NeronTateReal
import RequestProject.Faltings.NoetherModuliBridge
import RequestProject.Faltings.NoetherModuliRealization
import RequestProject.Faltings.NoetherToRRReverse
import RequestProject.Faltings.RRToHodgeReverse
import RequestProject.Faltings.Calculus.ReverseNodeNoetherToRR
import RequestProject.Faltings.Calculus.RRIncrementResolution
import RequestProject.Faltings.Calculus.HodgeIndex_ThmDE
import RequestProject.Faltings.Calculus.DetCohomologyGeometric
import RequestProject.Faltings.Calculus.FaltingsCalculus
import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Reachability
import RequestProject.Faltings.Calculus.ComponentCohomologyTransport
import RequestProject.Faltings.Calculus.ResidueFieldScalars
import RequestProject.Faltings.Calculus.GeometricInsertionIdentities
import RequestProject.Faltings.Calculus.DivisorZetaOrbitConvergence
import RequestProject.Faltings.Theorem5EffectivityBridge
import RequestProject.Faltings.Calculus.EllipticCurves_NoetherBridge
import RequestProject.Faltings.DeterminantThetaDegree
import RequestProject.Faltings.DeterminantThetaHeight
import RequestProject.Faltings.Calculus.DetRealizationComparison
import RequestProject.Faltings.Calculus.WeightedFibreHodgeRealization
import RequestProject.Faltings.Calculus.FibreFamilyDecomposition
import RequestProject.Faltings.Calculus.FibrePairingRealization
import RequestProject.Faltings.Calculus.FibreSignatureRealization
import RequestProject.Faltings.NoetherWeierstrassOrders

/-!
Two-paper Faltings formalization workbench, isolated from the existing
DRR and Parshin top-level builds. Import this module only when checking
the new proof slice; it does not claim the whole papers are formalized.

Coverage: graph/Poisson/Green combinatorics, Arakelov intersection
calculus, the Noether → Riemann–Roch → Hodge chain
(`NoetherToRRReverse`, `RRToHodgeReverse`, `RRVariation`), the
Theorem 2 volume estimate and its reverse (`Theorem2VolumeEstimate`,
`Section3VolumeReverse`), strict canonical positivity
(`Theorem5Positivity`), the zeta endpoint (`Theorem8Zeta`), the
Jacobian / Néron–Tate / theta-divisor infrastructure
(`JacobianReal`, `NeronTateReal`, `ThetaHeight`, `ThetaDivisorReal`),
the Hodge-index signature module (`HodgeIndex_ThmDE`), and the
DRR-to-Noether bridge (`NoetherModuliBridge`) and its realization
from Weierstrass data (`NoetherModuliRealization`). Theorem 1's complete
statement — canonical-measure identification, intrinsic residue norm,
and determinant-line comparison — is in `DetCohomologyGeometric`
(wired into `FaltingsCalculus`).

Note: `Audit.lean` imports this root and is therefore intentionally
not imported back (import cycle).
-/
