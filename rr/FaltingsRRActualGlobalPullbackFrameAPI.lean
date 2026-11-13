import FaltingsRRActualGlobalOmegaFrameNormalization
import FaltingsRRActualResidueFrameTransport
import RequestProject.SerreLambda.SerreTargetFramesOmega
import RequestProject.ClosedImmersion.LineBundleCoherenceCore
import RequestProject.Mumford.ExternalTensorSections
import RequestProject.Mumford.ExternalTensorBalanced
import RequestProject.Mumford.ExternalTensorOpenIso

/-! Narrow accepted pullback-frame constructors for SAME global-e integration.
Existing checked private generic adjunction-unit producers are referenced
by their literal kernel declarations;no proof/interface premise is added. -/
-- Port note (A2): the redeclarations of `ArithCoh.SerreLambda.serrePullbackSection{,_res,_smul}`,
-- `serrePullbackLineCoordinates_generator_typed`, `ArithCoh.Curves.ModuleTrivialOn.restrict`,
-- `ArithCoh.Mumford.ExternalTensorSections.pulledSection{,_res,_source_res}`,
-- `ArithCoh.Mumford.ExternalTensorBalanced.pulledSection_smul` and
-- `ArithCoh.Mumford.ExternalTensorOpenIso.{frameIsoOfTop, restrictionFrame{,_generator},
-- pullbackCoordinates{,_generator,_section}}` were removed; their bodies agree with the
-- owners imported above.
