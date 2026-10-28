module

public import RequestProject.Jorgenson.Degeneration.SpinRadialWeakAdjoint

/-! # The actual unbounded spin Laplacian on its original smooth core

Both actual domain conditions for A* A are proved for every compact smooth
radial test. Its coefficient is the already derived -f″+Vf, with the same
signed spin potential. This connects the unbounded construction to the
geometric differential expression, rather than only supplying an abstract
positive operator with a resolvent.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- Literal second-order coefficient of the original smooth-core composite. -/
theorem testAdjoint_testFactor_apply (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) (r : ℝ) :
    testAdjoint ℓ k hℓ (testFactor ℓ k hℓ f) r =
      -deriv (deriv f) r + (radialPotential ℓ k r : ℂ) * f r := by
  have hf := (contDiff_infty_iff_deriv.mp f.contDiff).1 r
  have hdf := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp f.contDiff).2).1 r
  have hW := (superpotential_deriv hℓ k r).ofReal_comp
  have hd := (hdf.hasDerivAt.sub (hW.mul hf.hasDerivAt)).deriv
  change deriv (fun s => deriv f s - (superpotential ℓ k s : ℂ) * f s) r = _ at hd
  rw [testAdjoint_apply]
  change -deriv (fun s => deriv f s - (superpotential ℓ k s : ℂ) * f s) r -
      (superpotential ℓ k r : ℂ) * (deriv f r - (superpotential ℓ k r : ℂ) * f r) = _
  rw [hd]
  unfold radialPotential superpotential
  push_cast
  ring

/-- The genuine Hilbert composite agrees with this precise original smooth core. -/
theorem closedFactor_square_onTest (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) :
    ∃ hd : closedFactor ℓ k hℓ ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ ∈
        (closedFactor ℓ k hℓ).adjoint.domain,
      (closedFactor ℓ k hℓ).adjoint
        ⟨closedFactor ℓ k hℓ ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩, hd⟩ =
          testL2 (testAdjoint ℓ k hℓ (testFactor ℓ k hℓ f)) := by
  have he := closedFactor_onTest ℓ k hℓ f
  have hd : closedFactor ℓ k hℓ ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ ∈
      (closedFactor ℓ k hℓ).adjoint.domain :=
    he.symm ▸ testL2_mem_adjointDomain ℓ k hℓ (testFactor ℓ k hℓ f)
  refine ⟨hd, ?_⟩
  calc
    _ = (closedFactor ℓ k hℓ).adjoint
        ⟨testL2 (testFactor ℓ k hℓ f), testL2_mem_adjointDomain ℓ k hℓ (testFactor ℓ k hℓ f)⟩ :=
      congrArg (closedFactor ℓ k hℓ).adjoint (Subtype.ext he)
    _ = _ := closedFactor_adjoint_onTest ℓ k hℓ (testFactor ℓ k hℓ f)

end ArithCoh.Jorgenson.Degeneration.Spin
