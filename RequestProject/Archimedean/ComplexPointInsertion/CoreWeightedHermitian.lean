import RequestProject.Archimedean.ComplexPointInsertion.WeightedEquivalenceHermitian
noncomputable section
namespace ArithCoh.Archimedean.ComplexPointInsertion

def coreNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (x : V) : ℝ :=
  Real.sqrt (c.inner x x).re

def coreWeightedHermitian {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    (c : InnerProductSpace.Core ℂ W) (g : ℝ) (hg : 0 < g) :
    InnerProductSpace.Core ℂ V := by
  letI := c
  letI : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ W := InnerProductSpace.ofCore c.toCore
  exact weightedEquivalenceHermitianCore e g hg

theorem coreWeightedHermitian_norm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    (c : InnerProductSpace.Core ℂ W) (g : ℝ) (hg : 0 < g) (x : V) :
    coreNorm (coreWeightedHermitian e c g hg) x = coreNorm c (e x) / g := by
  letI := c
  letI : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ W := InnerProductSpace.ofCore c.toCore
  exact weightedEquivalenceHermitianCore_norm e g hg x

theorem coreNorm_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (a : ℂ) (x : V) :
    coreNorm c (a • x) = ‖a‖ * coreNorm c x := by
  letI := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  exact norm_smul a x

end ArithCoh.Archimedean.ComplexPointInsertion
