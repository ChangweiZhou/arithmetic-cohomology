module

public import RequestProject.Archimedean.WentworthDiskRadialMap
public import RequestProject.Archimedean.WentworthCircleWeakDomain

set_option autoImplicit false

/-! Genuine L² classes of the actual interior circles, with their derived
Fourier coefficients. This is an attachment of the harmonic field to geometric
circle L², rather than a boundary multiplier assigned by definition. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open MeasureTheory
attribute [-simp] coeff_eq_integral

/-- The genuine L² class of the continuous radial restriction. -/
def radialTrace (f : H) (q : ℝ) : H :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (radialBoundaryMap f q)

theorem hasSum_radialTrace (f : H) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℤ => (coeff f n * (((q ^ n.natAbs : ℝ) : ℂ))) • mode n)
      (radialTrace f q) := by
  have hs := (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ).hasSum
    (summable_radialModeMap f q hq0 hq1).hasSum
  have hm (n : ℤ) : ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ
      (fourier n : C(Angle, ℂ)) = mode n :=
    (congrFun (coe_fourierBasis (T := 2 * Real.pi)) n).symm
  simpa only [radialModeMap, map_smul, hm, radialTrace, radialBoundaryMap] using hs

/-- The radial coefficient equation is derived from actual uniformly convergent
circle restrictions and the Hilbert pairing. -/
theorem coeff_radialTrace (f : H) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℤ) :
    coeff (radialTrace f q) n = coeff f n * (((q ^ n.natAbs : ℝ) : ℂ)) := by
  have hh := (innerSL ℂ (mode n)).hasSum (hasSum_radialTrace f q hq0 hq1)
  change HasSum (fun m : ℤ => inner ℂ (mode n)
    ((coeff f m * (((q ^ m.natAbs : ℝ) : ℂ))) • mode m))
    (inner ℂ (mode n) (radialTrace f q)) at hh
  simp only [inner_smul_right, ← coeff_eq_inner, coeff_mode] at hh
  apply hh.unique
  convert hasSum_ite_eq n (coeff f n * (((q ^ n.natAbs : ℝ) : ℂ))) using 1
  funext m
  by_cases hm : m = n
  · subst m
    simp
  · simp [hm]

/-- The continuous representative really is the original harmonic field on
that physical concentric circle, almost everywhere for the fixed Haar measure. -/
theorem radialTrace_ae_field (f : H) (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < ε) :
    (radialTrace f (r / ε) : Angle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ => diskFourierField f ε ((r : ℂ) * fourier 1 θ) := by
  have he := (radialBoundaryMap f (r / ε)).coeFn_toLp (p := 2) (𝕜 := ℂ)
    AddCircle.haarAddCircle
  filter_upwards [he] with θ hθ
  exact hθ.trans (radialBoundaryMap_eq_field f ε hε r hr0 hr1 θ)

end ArithCoh.Archimedean.WentworthCircle
end
