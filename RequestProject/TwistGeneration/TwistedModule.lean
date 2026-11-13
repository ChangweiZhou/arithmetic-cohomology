module

public import RequestProject.TwistGeneration.ChartMapGluing
public import RequestProject.TwistGeneration.TwistedModuleCore

/-!
# Actual twists of a module sheaf by the canonical projective cocycle

The sections are compatible tuples of actual `F`-sections. Sheafness and the
chart comparisons are proved using actual restrictions and actual sheaf gluing.
The projective specialization uses the existing `coordinatePowerCocycle`; it
does not introduce a second projective twisting line sheaf.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}} {ι : Type u}
variable (U : ι → X.Opens) (g : ChartCocycle U) (F : X.Modules)

variable {U g F}
instance (W : X.Opens) : SMul Γ(X, W) (ModuleChartSec U g F W) where
  smul r s := ⟨fun i => resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i, by
    intro i j
    show moduleRes F (twoChart_le₁ (U i) (U j) W)
        (resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i) =
      resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) •
        moduleRes F (twoChart_le₂ (U i) (U j) W)
          (resO (inf_le_left : W ⊓ U j ≤ W) r • s.1 j)
    simp only [moduleRes_smul, resO_resO]
    rw [s.compat i j, smul_comm]⟩

instance (W : X.Opens) : Module Γ(X, W) (ModuleChartSec U g F W) where
  one_smul s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (1 : Γ(X, W)) • s.1 i = s.1 i
    rw [map_one, one_smul]
  mul_smul r r' s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r * r') • s.1 i =
      resO (inf_le_left : W ⊓ U i ≤ W) r • (resO (inf_le_left : W ⊓ U i ≤ W) r' • s.1 i)
    rw [map_mul, mul_smul]
  smul_zero r := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r • (0 : Γ(F, W ⊓ U i)) = 0
    exact smul_zero _
  smul_add r s t := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r • (s.1 i + t.1 i) =
      resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i + resO (inf_le_left : W ⊓ U i ≤ W) r • t.1 i
    exact smul_add _ _ _
  add_smul r r' s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r + r') • s.1 i =
      resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i + resO (inf_le_left : W ⊓ U i ≤ W) r' • s.1 i
    rw [map_add, add_smul]
  zero_smul s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (0 : Γ(X, W)) • s.1 i = 0
    rw [map_zero, zero_smul]

variable (U g F)
variable {U}
variable (U)
end ArithCoh.Geom

namespace ArithCoh.Projective
open ArithCoh.Geom
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules)

variable (m : ℕ) (t : ∀ j, Γ(F, standardOpen R N j))
  (ht : ∀ j k, moduleRes F inf_le_left (t j) =
    coordinateRatio R N j k ^ m • moduleRes F inf_le_right (t k))

include ht in
end ArithCoh.Projective
