module

public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault
public import RequestProject.Archimedean.ChartDbarKernel
public import RequestProject.Archimedean.ComplexFibreCompact
public import Mathlib.Geometry.Manifold.Complex

/-!
# Holomorphic scalars on the actual compact complex fibre

The existing analytic overlap theorem constructs the complex manifold on the
original point topology and chosen charted space. Vanishing of the literal
smooth scalar dbar implies genuine complex manifold differentiability by the
proved chart Cauchy--Riemann criterion. Compactness gives local constancy.
Global constancy requires the explicit preconnectedness premise below; it is
not a field of `ProjectiveFlatRelativeCurve` and is not inferred here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarHolomorphicConstantsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The original global charts define a complex manifold because their
actual full-overlap transition maps have already been proved analytic. -/
theorem complexFibreComplexManifold :
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold (modelWithCornersSelf ℂ ℂ) 1 (ComplexRationalPoint C σ) := by
  letI := complexFibreChartedSpace C σ hSmooth
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℂ ℂ) 1
    (ComplexRationalPoint C σ)
  intro e e' he he'
  change e ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he
  change e' ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id,
    Set.inter_univ, id_eq] using
    (complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q).contDiffOn_of_completeSpace
      (n := 1)

/-- Vanishing of the original smooth scalar differential implies actual
holomorphicity. Real differentiability comes from the original smooth core;
it is essential because the real derivative is totalized outside its domain. -/
theorem complexFibreSmoothScalar_mdifferentiable_of_dbar_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : complexFibreGlobalScalarDbar C σ hSmooth f = 0) :
    letI := complexFibreChartedSpace C σ hSmooth
    MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f.val := by
  letI := complexFibreChartedSpace C σ hSmooth
  intro p
  let φ := complexFibreGlobalChartAt C σ hSmooth p
  have hp : p ∈ φ.source := complexFibreGlobalChartAt_mem_source C σ hSmooth p
  have hr : DifferentiableAt ℝ (complexFibreScalarInChart C σ hSmooth f.val p) (φ p) :=
    (complexFibreScalarInChart_contDiffAt C σ hSmooth f.val p (φ p)
      f.property (φ.map_source hp)).differentiableAt (by simp)
  have hz : localDbarForm (complexFibreScalarInChart C σ hSmooth f.val p) (φ p) = 0 := by
    exact congrArg
      (fun η : complexFibreCoherentSmooth01Submodule C σ hSmooth =>
        η.val p ⟨φ p, φ.map_source hp⟩) hf
  have hc : DifferentiableAt ℂ (complexFibreScalarInChart C σ hSmooth f.val p) (φ p) :=
    (localDbarForm_eq_zero_iff_differentiableAt hr).mp hz
  refine (mdifferentiableAt_iff (I := modelWithCornersSelf ℂ ℂ)
    (I' := modelWithCornersSelf ℂ ℂ) f.val p).mpr
      ⟨f.property.continuous.continuousAt, ?_⟩
  change DifferentiableWithinAt ℂ (complexFibreScalarInChart C σ hSmooth f.val p)
    (Set.range (id : ℂ → ℂ)) (φ p)
  exact hc.differentiableWithinAt

/-- Without any connectedness premise, the genuine smooth scalar kernel is
locally constant on the original compact complex fibre. -/
theorem complexFibreSmoothScalar_isLocallyConstant_of_dbar_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : complexFibreGlobalScalarDbar C σ hSmooth f = 0) :
    IsLocallyConstant f.val := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibreComplexManifold C σ hSmooth
  letI := complexRationalPoint_compactSpace C σ
  exact MDifferentiable.isLocallyConstant
    (complexFibreSmoothScalar_mdifferentiable_of_dbar_zero C σ hSmooth f hf)

/-- Preconnectedness is a visible premise on the unchanged geometric point
carrier, rather than an unproved property of the relative curve structure. -/
theorem complexFibreSmoothScalar_eq_const_of_dbar_zero
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : complexFibreGlobalScalarDbar C σ hSmooth f = 0) :
    ∃ c : ℂ, f.val = fun _ => c := by
  letI := hConnected
  exact IsLocallyConstant.exists_eq_const
    (complexFibreSmoothScalar_isLocallyConstant_of_dbar_zero C σ hSmooth f hf)

/-- The literal constant function, in the original global smooth scalar core. -/
def complexFibreSmoothScalarConstant (c : ℂ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun _ => c, ?_⟩
  intro p
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨continuousAt_const, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun _ : ℂ => c)
    (Set.range (id : ℂ → ℂ)) ((complexFibreGlobalChartAt C σ hSmooth p) p)
  exact contDiffWithinAt_const

theorem complexFibreSmoothScalarConstant_dbar (c : ℂ) :
    complexFibreGlobalScalarDbar C σ hSmooth
      (complexFibreSmoothScalarConstant C σ hSmooth c) = 0 := by
  apply Subtype.ext
  funext p z
  change localDbarForm (fun _ : ℂ => c) z.val = 0
  exact (localDbarForm_eq_zero_iff_differentiableAt
    (differentiableAt_const c : DifferentiableAt ℝ (fun _ : ℂ => c) z.val)).mpr
      (differentiableAt_const c)

/-- Exact kernel characterization on the original smooth scalar carrier. -/
theorem complexFibreSmoothScalar_dbar_zero_iff_constant
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreGlobalScalarDbar C σ hSmooth f = 0 ↔
      ∃ c : ℂ, f = complexFibreSmoothScalarConstant C σ hSmooth c := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := complexFibreSmoothScalar_eq_const_of_dbar_zero
      C σ hSmooth hConnected f hf
    exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact complexFibreSmoothScalarConstant_dbar C σ hSmooth c

end ArithCoh.Archimedean
