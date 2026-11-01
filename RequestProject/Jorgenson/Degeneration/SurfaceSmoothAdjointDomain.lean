module
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakAdjoint

/-! Extend a smooth integration-by-parts identity through the ORIGINAL closed
smooth graph. No regularity or closed-domain pairing is assumed. -/
@[expose] public noncomputable section
open Set TopologicalSpace
open scoped Topology InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable (L : LineAtlas M) (P : ComplexFibreFiniteFramePartition L)
  (A : ComplexFibreSmoothAreaDensity L) (H : ComplexFibreSmoothLineCoefficientMetric L)
local notation "T" => complexFibreIntegratedDbarOperator L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative L P A H

theorem originalSmoothPairing_closedDomain
    (w : ComplexFibreFormL2 L P H) (a : ComplexFibreLineL2 L P A H)
    (h : ∀ g : ComplexFibreLineEnergySection L P A H,
      ⟪a, complexFibreLineL2Embedding L P A H g⟫_ℂ =
        ⟪w, complexFibreLineL2SmoothDbar L P H A g⟫_ℂ)
    (v : (T).domain) : ⟪a, (v : ComplexFibreLineL2 L P A H)⟫_ℂ = ⟪w, T v⟫_ℂ := by
  have he := (complexFibreIntegratedGlobalGraphOfSmooth_denseRange L P A H).equalizer
    (g := fun t => inner ℂ a (J t)) (h := fun t => inner ℂ w (D t))
    (continuous_const.inner (J).continuous) (continuous_const.inner (D).continuous) (funext h)
  exact congrFun he (complexFibreIntegratedDbarDomainGraphLift L P A H v)

theorem originalSmoothPairing_mem_adjointDomain
    (w : ComplexFibreFormL2 L P H) (a : ComplexFibreLineL2 L P A H)
    (h : ∀ g : ComplexFibreLineEnergySection L P A H,
      ⟪a, complexFibreLineL2Embedding L P A H g⟫_ℂ =
        ⟪w, complexFibreLineL2SmoothDbar L P H A g⟫_ℂ) :
    w ∈ (T).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists («T» := T) w
    ⟨a, originalSmoothPairing_closedDomain L P A H w a h⟩
theorem originalSmoothPairing_adjoint_action
    (w : ComplexFibreFormL2 L P H) (a : ComplexFibreLineL2 L P A H)
    (h : ∀ g : ComplexFibreLineEnergySection L P A H,
      ⟪a, complexFibreLineL2Embedding L P A H g⟫_ℂ =
        ⟪w, complexFibreLineL2SmoothDbar L P H A g⟫_ℂ) :
    (T).adjoint ⟨w, originalSmoothPairing_mem_adjointDomain L P A H w a h⟩ = a :=
  LinearPMap.adjoint_apply_eq («T» := T)
    (complexFibreIntegratedDbarOperator_denseDomain L P A H) _
    (originalSmoothPairing_closedDomain L P A H w a h)
end ArithCoh.Jorgenson.Degeneration

