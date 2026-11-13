import RequestProject.Archimedean.ComplexFibreOriginalGreenDiagonalRegularizedQuotient
import RequestProject.Archimedean.ComplexFibreCartierEquationSimpleZero
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FieldSimp

/-!
# Actual ORIGINAL Green diagonal: remove the last punctured-denominator gap

For the genuine original complex curve and original point p, earlier
geometry constructs its exact Cartier point-ideal equation t on a
true principal affine chart, with t=0 at p. Crucially, the pinned
original Kähler/point-derivation construction already proves that
the analytic evaluation f(z)=t(z) has a SIMPLE ZERO at z=0:
 f(z)=z*u(z),   u analytic at 0,  u(0)=deriv f(0) ≠ 0.

This source applies that proof to the SAME geometrically produced
Cartier equation used by the ACTUAL global normalized Green function.
The independent global Green factorization already gives
 G(p,z)=|f(z)|*H_p(z),
with H_p positive and C-infinity on a neighborhood of the pole.

Intersect the two REAL neighborhoods. Because u is a local analytic
unit there, f(z)≠0 on the entire punctured neighborhood and
  G(p,z)/|z| = |u(z)|*H_p(z).
This identity uses the true original analytic equation and Green
regular part, not a toy polynomial quotient. It yields the exact
limit of the *first-order diagonal Green quotient*:
 lim_{z→0,z≠0} G(p,z)/|z| = |deriv f(0)|*H_p(0) > 0.

This closes the analytic nonvanishing/first-jet coefficient leaf
identified in iteration 103. It does NOT yet identify that value
with the canonical Hodge/Bergman adjunction norm, or construct the
diagonal determinant/Quillen/theta isometry. Those are the next
geometric comparison obligations, not an assumption hidden here.

Lean source U, no compiler or kernel receipt.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The ORIGINAL Cartier local equation has an isolated simple zero
at the genuine pole, and the actual normalized global Green function
has the correct first-order diagonal limit in that SAME local chart.

The limiting coefficient is the ACTUAL equation derivative times the
previously produced canonical normalized Green regular part, not a
freely supplied residue constant. -/
theorem complexFibreOriginalGreen_diagonal_firstJet_limit
    (p : ComplexRationalPoint C σ) :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    let E := complexFibrePrincipalChartEvaluationAlgHom
      C σ hSmooth p W i d.a rfl d.r
    let f : ℂ → ℂ := fun z => E z d.equation
    let H := complexFibreOriginalGreenPointCoefficient
      C σ hSmooth P A hConnected p
    let G := complexFibreCartierGreenInPrincipalChart
      C σ hSmooth P A hConnected p W i d.a rfl d.r
    deriv f 0 ≠ 0 ∧ 0 < H 0 ∧
      ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
        (∀ z ∈ S, z ≠ 0 →
          f z ≠ 0 ∧
            G z / ‖z‖ = ‖dslope f 0 z‖ * H z) ∧
        Tendsto (fun z => G z / ‖z‖)
          (𝓝[≠] (0 : ℂ))
          (𝓝 (‖deriv f 0‖ * H 0)) := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let E := complexFibrePrincipalChartEvaluationAlgHom
    C σ hSmooth p W i d.a rfl d.r
  let f : ℂ → ℂ := fun z => E z d.equation
  let H := complexFibreOriginalGreenPointCoefficient
    C σ hSmooth P A hConnected p
  let G := complexFibreCartierGreenInPrincipalChart
    C σ hSmooth P A hConnected p W i d.a rfl d.r
  have hker :
      RingHom.ker (E 0).toRingHom = Ideal.span {d.equation} := by
    exact (complexFibrePrincipalCartier_kernel_zero C σ hSmooth p
      W i d.a rfl d.r d.zero_mem).trans d.ideal_eq
  obtain ⟨hAnalytic,hu0,hFactor,huEvent⟩ :=
    complexFibrePrincipalChart_point_ideal_factor
      C σ hSmooth p W i d.a rfl d.r 0 d.zero_mem
      d.equation hker
  let u : ℂ → ℂ := dslope f 0
  have hDeriv : deriv f 0 ≠ 0 := by
    simpa only [dslope_same] using hu0
  obtain ⟨S₀,hOpen₀,hZero₀,hSmoothH,hPositive,hGreen⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  have hPosZero : 0 < H 0 := hPositive 0 hZero₀
  have hEvent : {z : ℂ | u z ≠ 0} ∈ 𝓝 (0 : ℂ) := huEvent
  obtain ⟨S₁,hS₁,hOpen₁,hZero₁⟩ := mem_nhds_iff.mp hEvent
  let S : Set ℂ := S₀ ∩ S₁
  have hOpenS : IsOpen S := hOpen₀.inter hOpen₁
  have hZeroS : (0 : ℂ) ∈ S := ⟨hZero₀,hZero₁⟩
  have hFormula (z : ℂ) (hzS : z ∈ S) (hz : z ≠ 0) :
      f z ≠ 0 ∧ G z / ‖z‖ = ‖u z‖ * H z := by
    have hu : u z ≠ 0 := hS₁ hzS.2
    have hf : f z = z * u z := by
      simpa only [sub_zero] using hFactor z
    have hfnz : f z ≠ 0 := by
      rw [hf]
      exact mul_ne_zero hz hu
    refine ⟨hfnz,?_⟩
    have hG : G z = ‖f z‖ * H z := (hGreen z hzS.1).symm
    calc
      G z / ‖z‖ = (‖f z‖ * H z) / ‖z‖ := by rw [hG]
      _ = (‖z‖ * ‖u z‖ * H z) / ‖z‖ := by
        rw [hf, norm_mul]
      _ = ‖u z‖ * H z := by
        field_simp [norm_ne_zero_iff.mpr hz]
  have hContH : ContinuousAt H (0 : ℂ) :=
    hSmoothH.continuousOn.continuousAt (hOpen₀.mem_nhds hZero₀)
  have hContU : ContinuousAt u (0 : ℂ) :=
    hAnalytic.continuousAt
  have hContProduct :
      ContinuousAt (fun z : ℂ => ‖u z‖ * H z) (0 : ℂ) :=
    hContU.norm.mul hContH
  have hEventEq :
      (fun z : ℂ => G z / ‖z‖) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ => ‖u z‖ * H z) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hOpenS.mem_nhds hZeroS)]
      with z hzNotZero hzS
    have hz : z ≠ 0 := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hzNotZero
    exact (hFormula z hzS hz).2
  have hLimit :
      Tendsto (fun z : ℂ => G z / ‖z‖)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (‖u 0‖ * H 0)) :=
    (hContProduct.tendsto.mono_left nhdsWithin_le_nhds).congr'
      hEventEq.symm
  refine ⟨hDeriv,hPosZero,S,hOpenS,hZeroS,?_,?_⟩
  · intro z hzS hz
    exact hFormula z hzS hz
  · simpa only [u, dslope_same] using hLimit

end ArithCoh.Archimedean
