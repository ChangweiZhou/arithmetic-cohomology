module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmoothModes

/-! # Dense original smooth spin sections and their literal differential action

Density here is in the original L² norm. No graph-norm core assertion is made.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem smoothMode_mem_cylinderDomain (n : ℤ) (f : RadialTest) :
    cylinderModeEmbedding n (testL2 f) ∈ (closedCylinderLaplacian ℓ hℓ).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := closedCylinderLaplacian ℓ hℓ)
    (cylinder_smooth_mode_graph ℓ hℓ n f)

theorem closedCylinderLaplacian_onSmoothMode (n : ℤ) (f : RadialTest) :
    closedCylinderLaplacian ℓ hℓ
      ⟨cylinderModeEmbedding n (testL2 f), smoothMode_mem_cylinderDomain ℓ hℓ n f⟩ =
        cylinderModeEmbedding n (testL2 (testAdjoint ℓ (frequency n (1 / 2)) hℓ
          (testFactor ℓ (frequency n (1 / 2)) hℓ f))) := by
  apply (closedCylinderLaplacian ℓ hℓ).mem_graph_snd_inj
    ((closedCylinderLaplacian ℓ hℓ).mem_graph _)
    (cylinder_smooth_mode_graph ℓ hℓ n f)
  rfl

/-- The original coefficient is the half-mode times the actual signed-potential expression. -/
theorem coeFn_closedCylinderLaplacian_onSmoothMode (n : ℤ) (f : RadialTest) :
    (closedCylinderLaplacian ℓ hℓ
      ⟨cylinderModeEmbedding n (testL2 f), smoothMode_mem_cylinderDomain ℓ hℓ n f⟩ :
        CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => angularMode n (1 / 2) p.2.val *
        (-deriv (deriv f) p.1 + (radialPotential ℓ (frequency n (1 / 2)) p.1 : ℂ) * f p.1) := by
  rw [closedCylinderLaplacian_onSmoothMode]
  let t := testAdjoint ℓ (frequency n (1 / 2)) hℓ
    (testFactor ℓ (frequency n (1 / 2)) hℓ f)
  filter_upwards [coeFn_cylinderModeEmbedding n (testL2 t),
    cylinderFst_measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_testL2 t)]
    with p hp ht
  rw [hp]
  rw [show testL2 t p.1 = t p.1 from ht]
  rw [show t p.1 = -deriv (deriv f) p.1 +
    (radialPotential ℓ (frequency n (1 / 2)) p.1 : ℂ) * f p.1 from
    testAdjoint_testFactor_apply ℓ (frequency n (1 / 2)) hℓ f p.1]
  rfl

/-- The actual algebraic span of compact smooth separated spin sections. -/
def cylinderSmoothSpan : Submodule ℂ CylinderL2 :=
  Submodule.span ℂ (Set.range fun p : ℤ × RadialTest => cylinderModeEmbedding p.1 (testL2 p.2))

theorem cylinderSmoothSpan_le_domain :
    cylinderSmoothSpan ≤ (closedCylinderLaplacian ℓ hℓ).domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, f⟩, rfl⟩
  exact smoothMode_mem_cylinderDomain ℓ hℓ n f

/-- Density is proved in the actual cylinder L² topology from test density and actual coefficients. -/
theorem cylinderSmoothSpan_dense : Dense (cylinderSmoothSpan : Set CylinderL2) := by
  have ho : cylinderSmoothSpanᗮ = ⊥ := by
    apply le_antisymm
    · intro u hu
      change u = 0
      apply cylinder_eq_zero_of_coefficients
      intro n
      apply radialL2_eq_zero_of_test_inner
      intro f
      rw [inner_eq_zero_symm, ← cylinderCoefficient_pairing]
      exact (cylinderSmoothSpan.mem_orthogonal u).mp hu _
        (Submodule.subset_span ⟨(n, f), rfl⟩)
    · exact bot_le
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← cylinderSmoothSpan.orthogonal_orthogonal_eq_closure, ho,
    Submodule.bot_orthogonal_eq_top]

end ArithCoh.Jorgenson.Degeneration.Spin
