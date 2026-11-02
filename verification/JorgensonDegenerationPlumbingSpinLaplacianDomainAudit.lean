import RequestProject.Jorgenson.Degeneration.HilbertInverseResolvent
import RequestProject.Jorgenson.Degeneration.PlumbingSpinResolvent
import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianDomain
import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graphParametrization
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graphRelation
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.laplacian
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.denseRange
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.relation_zero
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graph_eq
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.forcing
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.resolvent_mem_graph
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.resolvent_mem_domain
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.on_resolvent
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.mem_domain_iff
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.denseDomain
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.formalAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_resolvent
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_mem_domain
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_eq
#print axioms ArithCoh.Jorgenson.Degeneration.HilbertResolvent.isSelfAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_compact
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_selfAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_positive
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_injective
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_contract
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_selfAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_closed
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_denseDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_composite
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_factorization
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinComposite_mem_laplacianDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_domain_iff
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_energy
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_nonnegative
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graphParametrization
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graphRelation
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.laplacian
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.denseRange
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.relation_zero
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.graph_eq
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.forcing
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.resolvent_mem_graph
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.resolvent_mem_domain
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.on_resolvent
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.mem_domain_iff
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.denseDomain
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.formalAdjoint
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_resolvent
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_mem_domain
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.adjoint_eq
#check @ArithCoh.Jorgenson.Degeneration.HilbertResolvent.isSelfAdjoint
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_compact
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_selfAdjoint
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_positive
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_injective
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_contract
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_selfAdjoint
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_closed
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_denseDomain
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinResolvent_composite
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_factorization
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinComposite_mem_laplacianDomain
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_domain_iff
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_energy
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.plumbingSpinDbarLaplacian_nonnegative
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_exterior_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedMetric_neck_weight
#check @ArithCoh.Jorgenson.Degeneration.Plumbing.graftedCoreLength_exact

noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Surface
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
example : IsSelfAdjoint (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  plumbingSpinDbarLaplacian_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A
example (x : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    x ∈ (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain ↔
      ∃ hx : x ∈ (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain,
        plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,hx⟩ ∈
          (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).adjoint.domain :=
  plumbingSpinDbarLaplacian_domain_iff B τ S P e₁ e₂ he₁ he₂ hcharts A x
example (u : (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    ∃ hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈
        (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain,
      ∃ hd : plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨u,hu⟩ ∈
          (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).adjoint.domain,
        (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).adjoint
          ⟨plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨u,hu⟩,hd⟩ =
          plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A u :=
  plumbingSpinDbarLaplacian_factorization B τ S P e₁ e₂ he₁ he₂ hcharts A u
#print plumbingSpinResolvent
#print plumbingSpinDbarLaplacian
