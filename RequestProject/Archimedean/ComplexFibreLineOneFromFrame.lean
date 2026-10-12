module

public import RequestProject.Archimedean.ComplexFibreFiniteFormReconstruction
public import RequestProject.Archimedean.ComplexFibreLineDescentSheaves
public import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives

/-!
# Original local one-forms from one smooth frame coefficient

A coefficient on a genuine frame chart is transported to every other chart
by the actual line coefficient times the conjugate chart derivative. The
existing line-frame and derivative cocycles prove the original one-form
descent condition, rather than supplying a new compatibility assumption.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineOneFromFramePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreFormFrameCoefficient_contDiffOn
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreFormFrameCoefficient C σ hSmooth L i j)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source := by
  have hgAn := complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j
  have hdAn := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).deriv
  have hg := (hgAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hd := (hdAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  exact hg.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hd)

theorem complexFibreFormFrameCoefficient_self
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreFormFrameCoefficient C σ hSmooth L i i z = 1 := by
  simp only [complexFibreFormFrameCoefficient,
    complexFibreLineFrameCoefficient_self C σ hSmooth L i z hz,
    complexFibreFrameTransition_deriv_self C σ hSmooth L i hz, star_one, mul_one]

theorem complexFibreFormFrameCoefficient_comp_transport
    (i j k : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hij : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (hk : (complexFibreLineFrameChart C σ hSmooth L i).symm z ∈
      (complexFibreLineFrameChart C σ hSmooth L k).source) :
    complexFibreFormFrameCoefficient C σ hSmooth L i j z *
      complexFibreFormFrameCoefficient C σ hSmooth L j k
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) =
      complexFibreFormFrameCoefficient C σ hSmooth L i k z := by
  have hg := complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L i j k z hij hk
  have hd := complexFibreFrameTransition_deriv_cocycle C σ hSmooth L i j k hij ⟨hij.1, hk⟩
  unfold complexFibreFormFrameCoefficient
  rw [hd, star_mul']
  calc
    _ = (complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        complexFibreLineFrameCoefficient C σ hSmooth L j k
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
        (star (deriv ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k))
            (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
          star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by ring
    _ = _ := by rw [hg]

/-- Construct an original smooth line-valued (0,1)-form on an actual open
contained in one original frame chart. -/
def complexFibreOpenLineOneFromFrameOn
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart C σ hSmooth L V i).target) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L V := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L V
  let b := complexFibreFormFrameCoefficient C σ hSmooth L
  let F : ∀ j : ComplexFibreLineFrameChartIndex C σ L, ℂ → ℂ :=
    fun j z => b j i z * u (((φ j).symm.trans (φ i)) z)
  refine ⟨fun j z => form01 (F j z.val), ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun z => form01 (F j z), ?_, fun _ => rfl⟩
    intro z hz
    have hzji : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz.1, hV hz.2⟩
    have hb : ContDiffAt ℝ ∞ (b j i) z :=
      (complexFibreFormFrameCoefficient_contDiffOn C σ hSmooth L j i).contDiffAt
        (((φ j).symm.trans (φ i)).open_source.mem_nhds hzji)
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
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
    have hc := complexFibreFormFrameCoefficient_comp_transport C σ hSmooth L j k i hjk hi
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
      complexFibreLineFrameCoefficient C σ hSmooth L j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star ((fderiv ℝ ((φ j).symm.trans (φ k)) z) v))
    rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth L j k hjk).complexToReal_fderiv.fderiv]
    change F j z * star v =
      complexFibreLineFrameCoefficient C σ hSmooth L j k z *
        (F k (((φ j).symm.trans (φ k)) z) *
          star (deriv ((φ j).symm.trans (φ k)) z * v))
    rw [hFk]
    simp only [b, complexFibreFormFrameCoefficient, star_mul']
    ring

/-- On the chosen frame the actual form has exactly the prescribed coefficient. -/
theorem complexFibreOpenLineOneFromFrameOn_self
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ)
    (hu : ContDiffOn ℝ ∞ u (complexFibreOpenLineFrameChart C σ hSmooth L V i).target)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L V i).target}) :
    (complexFibreOpenLineOneFromFrameOn C σ hSmooth L V i hV u hu).val i z =
      form01 (u z.val) := by
  change form01 (complexFibreFormFrameCoefficient C σ hSmooth L i i z.val *
    u ((complexFibreLineFrameChart C σ hSmooth L i)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val))) = _
  rw [complexFibreFormFrameCoefficient_self C σ hSmooth L i z.property.1,
    (complexFibreLineFrameChart C σ hSmooth L i).right_inv z.property.1, one_mul]

end ArithCoh.Archimedean

