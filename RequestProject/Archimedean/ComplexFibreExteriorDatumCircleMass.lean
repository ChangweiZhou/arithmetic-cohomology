module

public import RequestProject.Archimedean.ComplexFibreScalarCircleMass
public import RequestProject.Archimedean.ComplexFibreScalarHarmonicExteriorExtension

set_option autoImplicit false

/-! The actual collar mass estimate for a real exterior datum smooth on an
open neighborhood of the closed cap. The global extension and Green sign
are both derived, while the conclusion evaluates only the supplied datum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorDatumCircleMassTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include P A

/-- A genuine geometric version of the mass step in Wentworth Lemma 3.3.
Only exterior smoothness, real values and literal local harmonicity are
supplied. No global extension, exterior normal, Green positivity or abstract
bounded boundary operator is an input. -/
theorem complexFibreExteriorDatum_circleMass_outer_le_inner
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (U : Set (ComplexRationalPoint C σ)) (hU : IsOpen U)
    (hUcap : ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a))ᶜ ⊆ U)
    (f : ComplexRationalPoint C σ → ℂ)
    (hf : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f U)
    (hreal : ∀ p ∈ U, (f p).im = 0)
    (hharm : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f p)
          ((complexFibreGlobalChartAt C σ hSmooth p) p) = 0) :
    complexFibreScalarCircleMass C σ hSmooth f j b ≤
      complexFibreScalarCircleMass C σ hSmooth f j a := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  have hAj : Metric.ball (0 : ℂ) (Real.exp a) ⊆ φ.target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab))).trans hBj
  obtain ⟨F, he, hr⟩ := exists_complexFibreScalarCoordinateExteriorExtension
    C σ hSmooth j a hAj U hU hUcap f hf hreal
  have hzero : ∀ p, p ∉ φ.symm '' Metric.ball (0 : ℂ) (Real.exp a) →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val p = 0 := by
    intro p hp
    exact complexFibreSmoothScalarLaplacian_zero_of_germ C σ hSmooth A F f p
      (he.filter_mono (nhds_le_nhdsSet hp)) (hharm p hp)
  have hmass (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
      complexFibreScalarCircleMass C σ hSmooth F.val j t =
        complexFibreScalarCircleMass C σ hSmooth f j t := by
    unfold complexFibreScalarCircleMass
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    have hradius : ‖complexCoordinate (logPolar (t, θ))‖ = Real.exp t := by
      rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq, two_mul, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    let z := complexCoordinate (logPolar (t, θ))
    have hz : z ∈ φ.target := hBj (by
      simpa only [z, Metric.mem_closedBall, dist_zero_right, hradius] using Real.exp_le_exp.mpr htb)
    have hp : φ.symm z ∉ φ.symm '' Metric.ball (0 : ℂ) (Real.exp a) := by
      rintro ⟨w, hw, hwz⟩
      have heq : w = z := by
        calc
          w = φ (φ.symm w) := (φ.right_inv (hAj hw)).symm
          _ = φ (φ.symm z) := congrArg φ hwz
          _ = z := φ.right_inv hz
      subst w
      have hn : Real.exp a ≤ ‖z‖ := by rw [hradius]; exact Real.exp_le_exp.mpr hat
      exact (not_lt_of_ge hn) (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    rw [he.self_of_nhdsSet hp]
  have h := complexFibreSmoothScalar_exterior_circleMass_outer_le_inner
    C σ hSmooth P A F hr j a b hab hBj hzero
  rwa [hmass b hab le_rfl, hmass a le_rfl hab] at h

end ArithCoh.Archimedean
end
