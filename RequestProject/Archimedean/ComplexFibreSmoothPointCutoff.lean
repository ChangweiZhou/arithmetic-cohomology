module

public import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartTest
public import RequestProject.Archimedean.ChartCutoffLogReality

/-!
# Actual original smooth point cutoffs

The cutoff is an existing compact real chart test on the open preimage of the
requested geometric neighborhood. Extending that test gives an original global
smooth scalar. Its support control and constant germ are conclusions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance smoothPointCutoffTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothPointCutoffT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- A real original smooth cutoff equal to one near a specified original point,
with its entire closed support in the specified open neighborhood. -/
theorem complexFibre_exists_real_smooth_point_cutoff
    (p : ComplexRationalPoint C σ) (W : Set (ComplexRationalPoint C σ))
    (hW : IsOpen W) (hp : p ∈ W) :
    ∃ χ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (∀ x, (χ.val x).im = 0) ∧ χ.val =ᶠ[𝓝 p] 1 ∧ tsupport χ.val ⊆ W := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  let Ω := complexFibreLineFrameTarget C σ hSmooth O i
  have hps : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  let V : Opens ℂ := ⟨φ.target ∩ φ.symm ⁻¹' W, φ.isOpen_inter_preimage_symm hW⟩
  have hpV : φ p ∈ V := by
    refine ⟨φ.map_source hps, ?_⟩
    change φ.symm (φ p) ∈ W
    rw [φ.left_inv hps]
    exact hp
  let t₀ := chartLogCutoff V (φ p) hpV
  let t : 𝓓(Ω, ℂ) :=
    ⟨t₀, t₀.contDiff, t₀.hasCompactSupport, fun z hz => (t₀.tsupport_subset hz).1⟩
  let χ := complexFibreCanonicalScalarChartTest C σ hSmooth p t
  have hval (x : ComplexRationalPoint C σ) (hx : x ∈ φ.source) :
      χ.val x = t₀ (φ x) := by
    have h := complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth p t
      (φ x) (φ.map_source hx)
    change χ.val (φ.symm (φ x)) = t₀ (φ x) at h
    rwa [φ.left_inv hx] at h
  have hsupp : tsupport χ.val ⊆ W := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := complexFibreCanonicalScalarChartTest_tsupport_subset
      C σ hSmooth p t hx
    exact (t₀.tsupport_subset hz).2
  refine ⟨χ, ?_, ?_, hsupp⟩
  · intro x
    by_cases hx : x ∈ φ.source
    · rw [hval x hx]
      apply Complex.conj_eq_iff_im.mp
      exact congrArg (fun u : 𝓓(V, ℂ) => u (φ x))
        (chartLogCutoff_conj_fixed V (φ p) hpV)
    · have hz : χ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx
        (complexFibreCanonicalScalarChartTest_tsupport_subset_source C σ hSmooth p t h))
      rw [hz, Complex.zero_im]
  · have hc := chartLogCutoff_eventuallyEq_one V (φ p) hpV
    filter_upwards [φ.open_source.mem_nhds hps,
      (φ.continuousAt hps).eventually hc] with x hx hcx
    change χ.val x = 1
    rw [hval x hx]
    exact hcx

end ArithCoh.Archimedean
