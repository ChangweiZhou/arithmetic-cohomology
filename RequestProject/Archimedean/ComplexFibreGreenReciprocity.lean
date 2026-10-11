module

public import RequestProject.Archimedean.ComplexFibreNormalizedGreenGermLaplacian
public import RequestProject.Archimedean.ComplexFibreSmoothPointCutoff

/-!
# Actual two-point reciprocity of the constructed normalized Green potential

Disjoint original smooth point cutoffs remove the two separate singularities.
The remaining original globally smooth scalars transpose by the actual Green
identity. The actual non-pole germ equation makes each singular remainder pair
with the other smooth action as multiplication by minus inverse area. The two
zero means then cancel the remaining constant terms.

No kernel symmetry, joint measurability or regularity, delta approximation,
probability-area normalization, or additional PDE premise is assumed. The
original geometric point carrier, arbitrary smooth positive area, and explicit
preconnectedness are retained. The result supplies the reciprocity used in
Faltings, Calculus on arithmetic surfaces, Theorem 1 proof, p.396.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance greenReciprocityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance greenReciprocityPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance greenReciprocityPointBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance greenReciprocityPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Removing a genuine constant-near-pole cutoff makes the literal potential
an original globally smooth scalar, including at the original pole. -/
def complexFibreGreenCutoffRemainder
    (q : ComplexRationalPoint C σ)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hχ : χ.val =ᶠ[𝓝 q] 1) : complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun x => (1 - χ.val x) * (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q x, ?_⟩
  intro x
  by_cases hx : x = q
  · subst x
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hχ] with y hy
    change χ.val y = 1 at hy
    change (1 - χ.val y) * (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q y = 0
    rw [hy, sub_self, zero_mul]
  · let d := complexFibreSmoothScalarConstant C σ hSmooth 1 - χ
    have hd := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ)).mp (d.property x)
    have hU := (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ)).mp
      (complexFibreNormalizedLogPotential_contMDiffAt_of_ne C σ hSmooth P A hConnected q x hx)
    refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hd.1.mul hU.1, ?_⟩
    exact hd.2.mul hU.2

@[simp] theorem complexFibreGreenCutoffRemainder_apply
    (q : ComplexRationalPoint C σ)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hχ : χ.val =ᶠ[𝓝 q] 1) (x : ComplexRationalPoint C σ) :
    (complexFibreGreenCutoffRemainder C σ hSmooth P A hConnected q χ hχ).val x =
      (1 - χ.val x) * (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q x := rfl

/-- A real cutoff removes the singularity without losing pointwise reality. -/
theorem complexFibreGreenCutoffRemainder_im
    (q : ComplexRationalPoint C σ)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hχ : χ.val =ᶠ[𝓝 q] 1) (hχreal : ∀ x, (χ.val x).im = 0)
    (x : ComplexRationalPoint C σ) :
    ((complexFibreGreenCutoffRemainder C σ hSmooth P A hConnected q χ hχ).val x).im = 0 := by
  rw [complexFibreGreenCutoffRemainder_apply, Complex.mul_im,
    Complex.sub_im, Complex.one_im, hχreal x,
    complexFibreNormalizedLogPotential_im, sub_self, zero_mul, mul_zero, zero_add]

/-- Outside the closed support of the cutoff the smooth remainder has exactly
the original potential's germ, not merely its value or an almost-everywhere germ. -/
theorem complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
    (q : ComplexRationalPoint C σ)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hχ : χ.val =ᶠ[𝓝 q] 1) (x : ComplexRationalPoint C σ)
    (hx : x ∉ tsupport χ.val) :
    (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q =ᶠ[𝓝 x] (complexFibreGreenCutoffRemainder C σ hSmooth P A hConnected q χ hχ).val := by
  have hz : χ.val =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hz] with y hy
  change χ.val y = 0 at hy
  rw [complexFibreGreenCutoffRemainder_apply]
  change (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q y = (1 - χ.val y) * (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q y
  rw [hy, sub_zero, one_mul]

/-- The exact algebraic consequence of the actual normalized weak identity
for one smooth cutoff remainder. All integrability claims are proved here. -/
theorem complexFibreNormalizedLogPotential_smooth_cutoff_pairing
    (p : ComplexRationalPoint C σ)
    (b t : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hcross : ∀ x, ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - b.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x = -(((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - b.val x)) :
    t.val p = (∫ x, b.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) +
      (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * ((∫ x, b.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) + (∫ x, t.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))) := by
  have hu := complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected p
  have hb : Integrable b.val (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := complexFibreGlobalAreaMeasure_integrable C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth b)
  have hbL : Integrable (fun x => b.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x) (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A _
      ((complexFibreSmoothScalar_continuous C σ hSmooth b).mul
        (complexFibreSmoothScalar_continuous C σ hSmooth ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t)))
  have hw := complexFibreNormalizedLogPotential_faltings_weak_identity
    C σ hSmooth P A hConnected p t
  have haL : Integrable (fun x => ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - b.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x) (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
    simpa only [sub_mul, Pi.sub_apply] using hw.1.sub hbL
  have haI : (∫ x, ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - b.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * (∫ x, b.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
    simp_rw [hcross]
    rw [integral_const_mul, integral_sub hu hb,
      complexFibreNormalizedLogPotential_integral]
    ring
  have hsplit : (∫ x, (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) =
      (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * (∫ x, b.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) + (∫ x, b.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
    have he : (fun x => (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x) =
        fun x => ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - b.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x + b.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x := by
      funext x
      ring
    rw [he, integral_add haL hbL, haI]
  calc
    t.val p = (∫ x, (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) t).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) + (((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * (∫ x, t.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
      rw [hw.2]
      ring
    _ = _ := by rw [hsplit]; ring

/-- Actual off-diagonal two-point reciprocity on the original geometric curve.
The only point condition is p ≠ q; the area remains arbitrary positive smooth
area and connectedness remains explicit. -/
theorem complexFibreNormalizedLogPotential_reciprocity
    (p q : ComplexRationalPoint C σ) (hpq : p ≠ q) : (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p q = (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q p := by
  obtain ⟨Wp, Wq, hWp, hWq, hpW, hqW, hdisj⟩ := t2_separation hpq
  obtain ⟨χp, hχpr, hχp, hχps⟩ :=
    complexFibre_exists_real_smooth_point_cutoff C σ hSmooth p Wp hWp hpW
  obtain ⟨χq, hχqr, hχq, hχqs⟩ :=
    complexFibre_exists_real_smooth_point_cutoff C σ hSmooth q Wq hWq hqW
  let bp := complexFibreGreenCutoffRemainder C σ hSmooth P A hConnected p χp hχp
  let bq := complexFibreGreenCutoffRemainder C σ hSmooth P A hConnected q χq hχq
  have hbpq : (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p q = bp.val q :=
    (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
      C σ hSmooth P A hConnected p χp hχp q
      (fun h => Set.disjoint_left.mp hdisj (hχps h) hqW)).self_of_nhds
  have hbqp : (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q p = bq.val p :=
    (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
      C σ hSmooth P A hConnected q χq hχq p
      (fun h => Set.disjoint_left.mp hdisj hpW (hχqs h))).self_of_nhds
  have hcrossp (x : ComplexRationalPoint C σ) :
      ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - bp.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) bq).val x = -(((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - bp.val x) := by
    by_cases hz : (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) p x - bp.val x = 0
    · rw [hz, zero_mul, mul_zero]
    · have hxs : x ∈ tsupport χp.val := by
        by_contra h
        exact hz (sub_eq_zero.mpr
          (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
            C σ hSmooth P A hConnected p χp hχp x h).self_of_nhds)
      have hxW : x ∈ Wp := hχps hxs
      have hxq : x ≠ q := by
        intro h
        subst x
        exact Set.disjoint_left.mp hdisj hxW hqW
      have hxns : x ∉ tsupport χq.val := fun h =>
        Set.disjoint_left.mp hdisj hxW (hχqs h)
      have hL := complexFibreNormalizedLogPotential_smooth_germ_laplacian
        C σ hSmooth A P hConnected q x hxq bq
        (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
          C σ hSmooth P A hConnected q χq hχq x hxns)
      rw [hL]
      ring
  have hcrossq (x : ComplexRationalPoint C σ) :
      ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q x - bq.val x) * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) bp).val x = -(((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * ((complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q x - bq.val x) := by
    by_cases hz : (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected) q x - bq.val x = 0
    · rw [hz, zero_mul, mul_zero]
    · have hxs : x ∈ tsupport χq.val := by
        by_contra h
        exact hz (sub_eq_zero.mpr
          (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
            C σ hSmooth P A hConnected q χq hχq x h).self_of_nhds)
      have hxW : x ∈ Wq := hχqs hxs
      have hxp : x ≠ p := by
        intro h
        subst x
        exact Set.disjoint_left.mp hdisj hpW hxW
      have hxns : x ∉ tsupport χp.val := fun h =>
        Set.disjoint_left.mp hdisj (hχps h) hxW
      have hL := complexFibreNormalizedLogPotential_smooth_germ_laplacian
        C σ hSmooth A P hConnected p x hxp bp
        (complexFibreGreenCutoffRemainder_germ_of_notMem_tsupport
          C σ hSmooth P A hConnected p χp hχp x hxns)
      rw [hL]
      ring
  have hp_pair := complexFibreNormalizedLogPotential_smooth_cutoff_pairing
    C σ hSmooth P A hConnected p bp bq hcrossp
  have hq_pair := complexFibreNormalizedLogPotential_smooth_cutoff_pairing
    C σ hSmooth P A hConnected q bq bp hcrossq
  have hbp_real : ∀ x, (bp.val x).im = 0 :=
    complexFibreGreenCutoffRemainder_im C σ hSmooth P A hConnected p χp hχp hχpr
  have hgreen : (∫ x, bp.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) bq).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) =
      (∫ x, bq.val x * ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) bp).val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
    calc
      _ = ∫ x, ((complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A) bp).val x * bq.val x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
        complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C σ hSmooth P A bp bq
          hbp_real (complexFibreSmoothScalarFaltingsLaplacian_im C σ hSmooth A bp hbp_real)
      _ = _ := integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
  rw [hbpq, hbqp, hq_pair, hp_pair, hgreen]
  ring

/-- Symmetry of the actual multiplicative Green function used for the point
insertion metrics in Faltings' Theorem 1, including its prescribed diagonal. -/
theorem complexFibreMultiplicativeGreen_reciprocity
    (p q : ComplexRationalPoint C σ) :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q =
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p := by
  by_cases hpq : p = q
  · subst q
    rfl
  · rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected p q (Ne.symm hpq),
      complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q p hpq,
      complexFibreNormalizedLogPotential_reciprocity C σ hSmooth P A hConnected p q hpq]

end ArithCoh.Archimedean
