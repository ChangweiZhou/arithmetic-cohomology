module

public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteFormReconstruction
public import RequestProject.Jorgenson.Surface.AtlasPort.LineDescentSheaves
public import RequestProject.Jorgenson.Surface.AtlasPort.FrameCoordinateDerivatives

/-!
# Original local one-forms from one smooth frame coefficient

A coefficient on a genuine frame chart is transported to every other chart
by the actual line coefficient times the conjugate chart derivative. The
existing line-frame and derivative cocycles prove the original one-form
descent condition, rather than supplying a new compatibility assumption.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreFormFrameCoefficient_contDiffOn
    (i j : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreFormFrameCoefficient 𝔛 i j)
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source := by
  have hgAn := complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i j
  have hdAn := (complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).deriv
  have hg := (hgAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hd := (hdAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  exact hg.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hd)

theorem complexFibreFormFrameCoefficient_self
    (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreFormFrameCoefficient 𝔛 i i z = 1 := by
  simp only [complexFibreFormFrameCoefficient,
    complexFibreLineFrameCoefficient_self 𝔛 i z hz,
    complexFibreFrameTransition_deriv_self 𝔛 i hz, star_one, mul_one]

theorem complexFibreFormFrameCoefficient_comp_transport
    (i j k : 𝔛.ι) {z : ℂ}
    (hij : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source)
    (hk : (complexFibreLineFrameChart 𝔛 i).symm z ∈
      (complexFibreLineFrameChart 𝔛 k).source) :
    complexFibreFormFrameCoefficient 𝔛 i j z *
      complexFibreFormFrameCoefficient 𝔛 j k
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) =
      complexFibreFormFrameCoefficient 𝔛 i k z := by
  have hg := complexFibreLineFrameCoefficient_comp_transport 𝔛 i j k z hij hk
  have hd := complexFibreFrameTransition_deriv_cocycle 𝔛 i j k hij ⟨hij.1, hk⟩
  unfold complexFibreFormFrameCoefficient
  rw [hd, star_mul']
  calc
    _ = (complexFibreLineFrameCoefficient 𝔛 i j z *
        complexFibreLineFrameCoefficient 𝔛 j k
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) *
        (star (deriv ((complexFibreLineFrameChart 𝔛 j).symm.trans
          (complexFibreLineFrameChart 𝔛 k))
            (((complexFibreLineFrameChart 𝔛 i).symm.trans
              (complexFibreLineFrameChart 𝔛 j)) z)) *
          star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) := by ring
    _ = _ := by rw [hg]

/-- Construct an original smooth line-valued (0,1)-form on an actual open
contained in one original frame chart. -/
def complexFibreOpenLineOneFromFrameOn
    (V : (TopologicalSpace.Opens 𝔐)) (i : 𝔛.ι)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart 𝔛 i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart 𝔛 V i).target) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 V := by
  let φ := complexFibreLineFrameChart 𝔛
  let ψ := complexFibreOpenLineFrameChart 𝔛 V
  let b := complexFibreFormFrameCoefficient 𝔛
  let F : ∀ j : 𝔛.ι, ℂ → ℂ :=
    fun j z => b j i z * u (((φ j).symm.trans (φ i)) z)
  refine ⟨fun j z => form01 (F j z.val), ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun z => form01 (F j z), ?_, fun _ => rfl⟩
    intro z hz
    have hzji : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz.1, hV hz.2⟩
    have hb : ContDiffAt ℝ ∞ (b j i) z :=
      (complexFibreFormFrameCoefficient_contDiffOn 𝔛 j i).contDiffAt
        (((φ j).symm.trans (φ i)).open_source.mem_nhds hzji)
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hui : ContDiffAt ℝ ∞ u (((φ j).symm.trans (φ i)) z) :=
      hu.contDiffAt ((ψ i).open_target.mem_nhds ((ψ i).map_source ⟨hV hz.2, hz.2⟩))
    exact ((hb.mul (hui.comp z hT)).smul contDiffAt_const).contDiffWithinAt
  · intro j z a v
    change F j z.val * star (a * v) = star a * (F j z.val * star v)
    rw [star_mul']
    ring
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    have hi : (φ j).symm z ∈ (φ i).source := hV hz.1.2
    have hc := complexFibreFormFrameCoefficient_comp_transport 𝔛 j k i hjk hi
    have hFk : F j z = b j k z * F k (((φ j).symm.trans (φ k)) z) := by
      change b j i z * u ((φ i) ((φ j).symm z)) =
        b j k z * (b k i ((φ k) ((φ j).symm z)) *
          u ((φ i) ((φ k).symm ((φ k) ((φ j).symm z)))))
      have hkp : (φ j).symm z ∈ (φ k).source := hjk.2
      have hkinv : (φ k).symm ((φ k) ((φ j).symm z)) = (φ j).symm z :=
        (φ k).left_inv hkp
      rw [hkinv, ← mul_assoc]
      exact congrArg (fun a : ℂ => a * u ((φ i) ((φ j).symm z))) hc.symm
    ext v
    change F j z * star v =
      complexFibreLineFrameCoefficient 𝔛 j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star ((fderiv ℝ ((φ j).symm.trans (φ k)) z) v))
    rw [(complexFibreFrameTransition_hasDerivAt 𝔛 j k hjk).complexToReal_fderiv.fderiv]
    change F j z * star v =
      complexFibreLineFrameCoefficient 𝔛 j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star (deriv ((φ j).symm.trans (φ k)) z * v))
    rw [hFk]
    simp only [b, complexFibreFormFrameCoefficient, star_mul']
    ring

/-- On the chosen frame the actual form has exactly the prescribed coefficient. -/
theorem complexFibreOpenLineOneFromFrameOn_self
    (V : (TopologicalSpace.Opens 𝔐)) (i : 𝔛.ι)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart 𝔛 i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart 𝔛 V i).target)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 V i).target}) :
    (complexFibreOpenLineOneFromFrameOn 𝔛 V i hV u hu).val i z =
      form01 (u z.val) := by
  change form01 (complexFibreFormFrameCoefficient 𝔛 i i z.val *
    u ((complexFibreLineFrameChart 𝔛 i)
      ((complexFibreLineFrameChart 𝔛 i).symm z.val))) = _
  rw [complexFibreFormFrameCoefficient_self 𝔛 i z.property.1,
    (complexFibreLineFrameChart 𝔛 i).right_inv z.property.1, one_mul]

end ArithCoh.Archimedean.AtlasPort.HodgeStar