module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderDeckQuotient
public import Mathlib.Topology.ContinuousMap.Basic

/-! # The actual cyclic hyperbolic quotient is the coordinate cylinder

The relation below is an explicit kernel, proved equal to the actual integer
hyperbolic-dilation orbit relation. Its quotient topology is homeomorphic to
ℝ × (ℝ/ℤ); no quotient identification is supplied as an input.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

def cyclicDilationSetoid (ℓ : ℝ) : Setoid UpperHalfPlane := Setoid.ker (cylinderProjection ℓ)

theorem cyclicDilationSetoid_iff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (z w : UpperHalfPlane) :
    (cyclicDilationSetoid ℓ).r z w ↔ ∃ n : ℤ, hyperbolicDilation ℓ n z = w :=
  cylinderProjection_eq_iff hℓ z w

abbrev HyperbolicCylinderQuotient (ℓ : ℝ) := Quotient (cyclicDilationSetoid ℓ)

theorem cylinderProjection_isOpenMap {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    IsOpenMap (cylinderProjection ℓ) := by
  have ha : IsOpenMap (fun θ : ℝ => (θ : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe
  change IsOpenMap ((Prod.map id (fun θ : ℝ => (θ : AddCircle (1 : ℝ)))) ∘
    (fermiHomeomorph ℓ hℓ).symm)
  exact (IsOpenMap.id.prodMap ha).comp (fermiHomeomorph ℓ hℓ).symm.isOpenMap

theorem cylinderProjection_isQuotientMap {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    Topology.IsQuotientMap (cylinderProjection ℓ) :=
  (cylinderProjection_isOpenMap hℓ).isQuotientMap (cylinderProjection_continuous ℓ)
    (cylinderProjection_surjective hℓ)

/-- The original upper-half-plane cyclic hyperbolic quotient has the actual cylinder
coordinates used in the metric and operator constructions. -/
def cyclicDilationQuotientHomeomorph (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    HyperbolicCylinderQuotient ℓ ≃ₜ ℝ × AddCircle (1 : ℝ) :=
  Topology.IsQuotientMap.homeomorph
    (f := ⟨cylinderProjection ℓ, cylinderProjection_continuous ℓ⟩)
    (cylinderProjection_isQuotientMap hℓ)

end ArithCoh.Jorgenson.Degeneration.Cylinder
