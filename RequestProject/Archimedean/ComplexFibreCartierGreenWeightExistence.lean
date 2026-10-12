import RequestProject.Archimedean.ComplexFibreCartierGreenWeight
import RequestProject.Archimedean.ComplexFibreCartierEquationExistence

/-!
# An actual Cartier Green coefficient from the original geometric premises

The Cartier equation, principal refinement, and affine lift are produced by
the original smooth complex fibre. The retained lift is anchored to the
original point; the retained chosen coordinate is zero there. The constructed
Green function has the literal positive smooth Cartier coefficient on a
produced open neighborhood, including the original point. Neither a local
equation, analytic unit, derivative, smooth coefficient, nor a chart comparison
is supplied. The original positive area and preconnectedness are unchanged.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance cartierGreenExistencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance cartierGreenExistenceSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

/-- The local Cartier metric endpoint has only the original geometric and
area inputs. Both coefficients are the literal previously constructed
functions; the original section and its whole positive smooth neighborhood
are outputs. The section equations hold also at the original pole. -/
theorem complexFibre_exists_positive_smooth_cartierGreenWeight :
    ∃ (a : ComplexFibreChartSectionRing C σ hSmooth q)
      (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
      let W := (complexFibre C σ).basicOpen a
      let i := (complexFibre C σ).basicOpen_le a
      let ψ := complexFibrePrincipalChart C σ hSmooth q W i a rfl r
      let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a rfl r
      let G := fun z : ℂ => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q
        (ComplexFibreAffinePoint.toComplexRationalPoint C σ W (ψ.symm z))
      AffineSchemePoint.mapOfLE (complexFibreMap C σ) i r =
        (complexFibreChosenChart C σ hSmooth q).center ∧
      ComplexFibreAffinePoint.toComplexRationalPoint C σ W r = q ∧
      ∃ (t : ComplexFibreOpenSectionRing C σ W) (S : Set ℂ),
        let H := complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a rfl r t
        let B := complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a rfl r t
        t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W) ∧
        RingHom.ker (E 0).toRingHom = Ideal.span {t} ∧
        IsOpen S ∧ (0 : ℂ) ∈ S ∧ S ⊆ ψ.target ∧
        ContDiffOn ℝ ∞ H S ∧ ContDiffOn ℝ ∞ B S ∧
        (∀ z ∈ S, 0 < H z) ∧ (∀ z ∈ S, 0 < B z) ∧
        (∀ z ∈ S, G z = ‖E z t‖ * H z) ∧
        (∀ z ∈ S, G z ^ 2 = Complex.normSq (E z t) * B z) ∧
        Tendsto (fun z => G z / ‖E z t‖) (𝓝[≠] (0 : ℂ))
          (𝓝 (Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re) /
            ‖deriv (fun z => E z t) 0‖)) ∧
        Tendsto (fun z => G z ^ 2 / Complex.normSq (E z t)) (𝓝[≠] (0 : ℂ))
          (𝓝 (Real.exp (-(2 * ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q).re)) /
            Complex.normSq (deriv (fun z => E z t) 0))) := by
  obtain ⟨a, r, hr, hz, t, htreg, hker⟩ :=
    complexFibreChosenChart_exists_cartierEquation C σ hSmooth q
  let W := (complexFibre C σ).basicOpen a
  let i := (complexFibre C σ).basicOpen_le a
  let ψ := complexFibrePrincipalChart C σ hSmooth q W i a rfl r
  let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth q W i a rfl r
  let G := fun z : ℂ => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q
    (ComplexFibreAffinePoint.toComplexRationalPoint C σ W (ψ.symm z))
  let H := complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected q W i a rfl r t
  let B := complexFibreCartierGreenWeight C σ hSmooth P A hConnected q W i a rfl r t
  have hanchor : ComplexFibreAffinePoint.toComplexRationalPoint C σ W r = q := by
    rw [← complexFibreAffinePoint_toGlobal_mapOfLE C σ i r, hr]
    exact (complexFibreChosenChart C σ hSmooth q).anchor
  have hpole := complexFibreCartierGreen_chartPole_eq_zero C σ hSmooth q
  have hξ : complexFibreCutoffLogChartPole C σ hSmooth q ∈ ψ.target := by
    simpa only [hpole] using hz
  have hkξ : RingHom.ker (E (complexFibreCutoffLogChartPole C σ hSmooth q)).toRingHom =
      Ideal.span {t} := by
    simpa only [hpole] using hker
  obtain ⟨S₀, ho₀, hp₀, htarget₀, hH, hB, hposH, hposB⟩ :=
    complexFibreCartierGreen_positive_smooth_near_pole
      C σ hSmooth P A hConnected q W i a rfl r t hξ hkξ
  have hzero₀ : (0 : ℂ) ∈ S₀ := by simpa only [hpole] using hp₀
  have he : G =ᶠ[𝓝 (0 : ℂ)] fun z => ‖E z t‖ * H z := by
    simpa only [hpole] using
      complexFibreCartierGreen_section_eventuallyEq
        C σ hSmooth P A hConnected q W i a rfl r t hξ hkξ
  have hn : {z : ℂ | G z = ‖E z t‖ * H z} ∩ S₀ ∈ 𝓝 (0 : ℂ) :=
    inter_mem he (ho₀.mem_nhds hzero₀)
  obtain ⟨S, hS, ho, hzero⟩ := mem_nhds_iff.mp hn
  have hsub : S ⊆ S₀ := fun z hzS => (hS hzS).2
  refine ⟨a, r, hr, hanchor, t, S, htreg, hker, ho, hzero,
    fun z hzS => htarget₀ (hsub hzS), hH.mono hsub, hB.mono hsub,
    fun z hzS => hposH z (hsub hzS), fun z hzS => hposB z (hsub hzS),
    fun z hzS => (hS hzS).1, ?_, ?_, ?_⟩
  · intro z hzS
    change G z ^ 2 = Complex.normSq (E z t) * B z
    rw [(hS hzS).1, mul_pow, ← Complex.normSq_eq_norm_sq,
      complexFibreCartierGreenNormCoefficient_sq]
  · simpa only [hpole] using
      complexFibreCartierGreen_ratio_limit
        C σ hSmooth P A hConnected q W i a rfl r t hξ hkξ
  · simpa only [hpole] using
      complexFibreCartierGreen_square_ratio_limit
        C σ hSmooth P A hConnected q W i a rfl r t hξ hkξ

end ArithCoh.Archimedean
