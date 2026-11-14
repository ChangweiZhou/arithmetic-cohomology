module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialDomain
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialMass
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckFermi
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSobolev

/-! The actual plumbing modes map into the ORIGINAL radial Hilbert space and
closed factor domain, preserving the genuine surface mass normalization. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (n : ℤ) (v : 𝓓(Spin.centralLogStrip τ,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)
include B τ S P e₁ e₂ he₁ he₂ hcharts n v
local notation "a" => Real.pi / τ.logLength
local notation "ell" => 2*Real.pi*(Real.pi / τ.logLength)
local notation "hEll" => ne_of_gt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos))

theorem plumbingSpinCentralMode_radialFactor_pullback (r φ : ℝ) :
    let w : ℂ := (Spin.orientedCoordinate a r : ℂ) + (φ : ℂ)*Complex.I
    Spin.testFactor ell (Cylinder.frequency n (1/2)) hEll
        (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)) r *
      Cylinder.angularMode n (1/2) (φ/(2*Real.pi)) =
    (2 / (a * Real.cosh r) : ℂ) *
      (Spin.logHalfFrame w * complexFibreOriginalLineDbarCoefficient L f (.inr ()) (Complex.exp w) *
        star (Complex.exp w)) := by
  dsimp only
  rw [plumbingSpinNeckMode_dbar_firstOrder B τ S P e₁ e₂ he₁ he₂ hcharts]
  rw [Spin.testFactor_apply]
  have hd : deriv (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)) r =
      (1/(a*Real.cosh r) : ℂ) * deriv (v : ℝ → ℂ) (Spin.orientedCoordinate a r) := by
    simpa only [Spin.plumbingRadialTest,Spin.centralProfile,Complex.real_smul,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one] using
      (Spin.complexRadialPullback_deriv (div_pos Real.pi_pos τ.logLength_pos).ne' v r _
      ((v.contDiff.differentiable (by simp) _).hasDerivAt)).deriv
  rw [hd]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.add_im,
    Complex.mul_im,Complex.ofReal_im,mul_one,zero_add]
  change ((1/(a*Real.cosh r) : ℂ) * deriv (v : ℝ → ℂ) (Spin.orientedCoordinate a r) -
    (Spin.superpotential ell (Cylinder.frequency n (1/2)) r : ℂ) *
      v (Spin.orientedCoordinate a r)) * Cylinder.angularMode n (1/2) (φ/(2*Real.pi)) =
    (2/(a*Real.cosh r) : ℂ) *
      ((deriv (v : ℝ → ℂ) (Spin.orientedCoordinate a r) -
        (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Spin.orientedCoordinate a r))/2 *
        Cylinder.angularMode n (1/2) (φ/(2*Real.pi)))
  unfold Spin.superpotential Cylinder.frequency Cylinder.warp
  push_cast
  field_simp

end ArithCoh.Jorgenson.Degeneration.Plumbing
