module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinClutchingContinuity
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinClutchingBundle
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinRestriction

/-! An actual complex vector bundle on the SAME compact plumbing fibre, from
fixed normalization spin data and the produced neck clutching. This constructs
the global bundle. Its global holomorphic square isomorphism and spin operator
identification remain separate obligations, not assumed here. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter)

theorem exteriorInclusion_mem_neck_range (x : B.exterior) :
    exteriorInclusion B τ x ∈ Set.range (neckInclusion B τ) ↔ x ∈ (overlap B τ).source := by
  constructor
  · rintro ⟨z,hz⟩
    exact ((OpenGluing.left_eq_right (overlap B τ) x z).mp hz.symm).1
  · intro hx
    exact ⟨overlap B τ x,((OpenGluing.left_eq_right (overlap B τ) x _).mpr ⟨hx,rfl⟩).symm⟩

theorem exteriorInclusion_preimage_neck_range :
    exteriorInclusion B τ ⁻¹' Set.range (neckInclusion B τ) = (overlap B τ).source := by
  ext x
  exact exteriorInclusion_mem_neck_range B τ x

variable (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

def plumbingSpinBundleCore : VectorBundleCore ℂ (Fiber B τ) ℂ (S.ι ⊕ Unit) := by
  let SE := openAtlas S B.exterior B.exterior_nonempty
  let PE := P.restrictOpen B.exterior B.exterior_nonempty
  apply clutchedSpinBundleCore SE PE (exteriorInclusion B τ)
    (Set.range (neckInclusion B τ)) (spinClutching B τ S P e₁ e₂)
    (exterior_openEmbedding B τ) (neck_openEmbedding B τ).isOpenMap.isOpen_range
    (fiber_cover B τ)
  · intro i x hi hv
    apply spinClutching_ne_zero B τ S P e₁ e₂ he₁ he₂ i x
    · simpa only [SE,openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hi
    · exact (exteriorInclusion_mem_neck_range B τ x).mp hv
  · intro i j x hx hv
    apply spinClutching_comp B τ S P e₁ e₂ he₁ he₂ i j x
    · simpa only [SE,openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
    · exact (exteriorInclusion_mem_neck_range B τ x).mp hv
  · intro i
    change ContinuousOn (spinClutching B τ S P e₁ e₂ i)
      (((openAtlas S B.exterior B.exterior_nonempty).chart i).source ∩
        exteriorInclusion B τ ⁻¹' Set.range (neckInclusion B τ))
    rw [exteriorInclusion_preimage_neck_range]
    simpa only [openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using
      spinClutching_continuousOn B τ S P e₁ e₂ he₁ he₂ i

/-- The produced native bundle has the Mathlib vector-bundle structure on
the SAME actual plumbing fibre. It is not an abstract replacement carrier. -/
theorem plumbingSpinBundle_vectorBundle :
    VectorBundle ℂ ℂ (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).Fiber := inferInstance

end ArithCoh.Jorgenson.Degeneration.Plumbing
