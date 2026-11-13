module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferCharts

/-!
# The exterior transfer, part 2: smooth sections from chart families (T5/T6)

Generic (any line atlas): a family of chart functions `G i : ℂ → ℂ`, smooth on the chart
targets and obeying the frame descent law `G i z = g_ij(z) G j (T_ij z)`, *is* a smooth section
(`mkSection`), with original coefficients `G i` on the targets (`coeff_mkSection`). A family
depending linearly on a parameter gives a real-linear map (`mkLinear`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter
open ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- Smoothness of a chart family on the chart targets. -/
def FamSmooth (G : 𝔛.ι → ℂ → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (G i) (complexFibreLineFrameChart 𝔛 i).target

/-- The frame descent law of a chart family. -/
def FamDescent (G : 𝔛.ι → ℂ → ℂ) : Prop :=
  ∀ i j z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
    G i z = complexFibreLineFrameCoefficient 𝔛 i j z *
      G j (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z)

variable {𝔛}

/-- **The smooth section of a smooth descending chart family.** -/
def mkSection (G : 𝔛.ι → ℂ → ℂ) (hs : FamSmooth 𝔛 G) (hd : FamDescent 𝔛 G) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun i z => G i z.val, fun i => ⟨G i, by
      simpa only [complexFibreOpenLineFrameChart_target, TopologicalSpace.Opens.coe_top,
        preimage_univ, inter_univ] using hs i, fun _ => rfl⟩,
    fun i j z hz => hd i j z ⟨hz.1.1, hz.2.1⟩⟩

theorem coeff_mkSection (G : 𝔛.ι → ℂ → ℂ) (hs : FamSmooth 𝔛 G) (hd : FamDescent 𝔛 G)
    (i : 𝔛.ι) {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 (mkSection G hs hd) i z = G i z := by
  classical
  rw [complexFibreOriginalLineCoefficient, dif_pos hz]
  rfl

/-- The original coefficient of a smooth section is smooth on the chart target. -/
theorem coeff_contDiffOn (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreOriginalLineCoefficient 𝔛 f i)
      (complexFibreLineFrameChart 𝔛 i).target :=
  (NeckTrace.chartRep_contDiffOn 𝔛 f i).congr fun _ hz =>
    complexFibreOriginalLineCoefficient_eq_representative 𝔛 f i hz

/-- The descent law of original coefficients. -/
theorem coeff_descent (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    FamDescent 𝔛 (complexFibreOriginalLineCoefficient 𝔛 f) :=
  fun i j _ hz => complexFibreOriginalLineCoefficient_transition 𝔛 f i j hz

/-- A smooth section is determined by its original coefficients on the targets. -/
theorem section_ext {f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤}
    (h : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      complexFibreOriginalLineCoefficient 𝔛 f i z = complexFibreOriginalLineCoefficient 𝔛 g i z) :
    f = g := by
  classical
  apply Subtype.ext
  funext i z
  have h' := h i z.val z.2.1
  rw [complexFibreOriginalLineCoefficient, dif_pos z.2.1, complexFibreOriginalLineCoefficient,
    dif_pos z.2.1] at h'
  exact h'

variable {𝔐' : Type} [TopologicalSpace 𝔐'] [CompactSpace 𝔐'] [T2Space 𝔐'] {𝔜 : LineAtlas 𝔐'}

/-- **A real-linear map of smooth sections from a linear family of chart families.** -/
def mkLinear (G : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ → 𝔛.ι → ℂ → ℂ)
    (hs : ∀ f, FamSmooth 𝔛 (G f)) (hd : ∀ f, FamDescent 𝔛 (G f))
    (hadd : ∀ f g i z, G (f + g) i z = G f i z + G g i z)
    (hsmul : ∀ (a : ℂ) f i z, G (a • f) i z = a * G f i z) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ where
  toFun f := mkSection (G f) (hs f) (hd f)
  map_add' f g := by
    apply Subtype.ext
    funext i z
    exact hadd f g i z.val
  map_smul' a f := by
    apply Subtype.ext
    funext i z
    exact hsmul a f i z.val

theorem coeff_mkLinear (G : complexFibreOpenSmoothLineZeroSubmodule 𝔜 ⊤ → 𝔛.ι → ℂ → ℂ)
    (hs : ∀ f, FamSmooth 𝔛 (G f)) (hd : ∀ f, FamDescent 𝔛 (G f))
    (hadd : ∀ f g i z, G (f + g) i z = G f i z + G g i z)
    (hsmul : ∀ (a : ℂ) f i z, G (a • f) i z = a * G f i z) (f) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 (mkLinear G hs hd hadd hsmul f) i z = G f i z :=
  coeff_mkSection _ (hs f) (hd f) i hz

end Generic

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
