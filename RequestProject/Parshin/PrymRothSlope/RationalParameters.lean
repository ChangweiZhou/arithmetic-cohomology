import RequestProject.Parshin.PrymRothSlope.Endpoints
import RequestProject.Parshin.PrymAllRational.FactorLower

/-!
Actual finite rational parameters represented by their primitive numerator
and positive denominator. The removed points are exactly zeros of the
frozen boundary section. Infinity contributes one bounded-height point and
is not needed for the height-filter endpoints. These are parameter-space
constructions, not geometric stable families or metric realizations.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymRothSlope
open PrymDoubleConicPell PrymFixedModelRealization

def PrimitiveSmoothParameter :=
  {z : ℤ × ℤ // 0 < z.2 ∧ Int.gcd z.1 z.2 = 1 ∧ homogeneousBoundary z.1 z.2 ≠ 0}

def parameterHeight (s : PrimitiveSmoothParameter) : ℝ :=
  fubiniStudyHeight (s.val.1:ℝ) (s.val.2:ℝ)

def parameterProximity (s : PrimitiveSmoothParameter) : ℝ :=
  26*parameterHeight s-Real.log |(homogeneousBoundary s.val.1 s.val.2:ℝ)|

def parameterSectionNorm (s : PrimitiveSmoothParameter) : ℝ :=
  |boundaryHomogeneousValue
    (unitRepresentative (s.val.1:ℝ) (s.val.2:ℝ)).1
    (unitRepresentative (s.val.1:ℝ) (s.val.2:ℝ)).2|

def rationalHeightFilter : Filter PrimitiveSmoothParameter := comap parameterHeight atTop

theorem parameterHeight_atTop : Tendsto parameterHeight rationalHeightFilter atTop :=
  tendsto_comap

theorem parameterHeight_nonneg (s : PrimitiveSmoothParameter) : 0 ≤ parameterHeight s := by
  have hv : (1:ℝ) ≤ s.val.2 := by
    exact_mod_cast (show (1:ℤ) ≤ s.val.2 by have h := s.property.1; omega)
  have hpos : (0:ℝ) < s.val.2 := by linarith
  have hbound := (radialLength_maximum_bounds (s.val.1:ℝ) (s.val.2:ℝ)).1
  have hvmax : (s.val.2:ℝ) ≤ max |(s.val.1:ℝ)| |(s.val.2:ℝ)| := by
    simpa [abs_of_pos hpos] using (le_max_right |(s.val.1:ℝ)| |(s.val.2:ℝ)|)
  have hR : 1 ≤ radialLength (s.val.1:ℝ) (s.val.2:ℝ) :=
    hv.trans (hvmax.trans hbound)
  exact Real.log_nonneg hR

theorem parameterSectionNorm_pos_and_log (s : PrimitiveSmoothParameter) :
    0 < parameterSectionNorm s ∧ parameterProximity s = -Real.log (parameterSectionNorm s) := by
  have hv : (0:ℝ) < s.val.2 := by exact_mod_cast s.property.1
  have hR := radialLength_pos (Or.inr hv.ne' : (s.val.1:ℝ) ≠ 0 ∨ (s.val.2:ℝ) ≠ 0)
  have hcast : (homogeneousBoundary s.val.1 s.val.2:ℝ) =
      boundaryHomogeneousValue (s.val.1:ℝ) (s.val.2:ℝ) := by
    rw [PrymAllRational.boundary_frame_eq]
    simp [homogeneousBoundary,homogeneousBoundaryValue,Int.cast_sum,Int.cast_mul,Int.cast_pow]
  have hraw : boundaryHomogeneousValue (s.val.1:ℝ) (s.val.2:ℝ) ≠ 0 := by
    rw [← hcast]
    exact_mod_cast s.property.2.2
  have hn : boundaryHomogeneousValue
      (unitRepresentative (s.val.1:ℝ) (s.val.2:ℝ)).1
      (unitRepresentative (s.val.1:ℝ) (s.val.2:ℝ)).2 ≠ 0 := by
    intro hz
    exact hraw (by rw [boundaryHomogeneousValue_normalize hR,hz,mul_zero])
  have hlog := boundaryHomogeneousValue_log_normalize hR hn
  refine ⟨abs_pos.mpr hn, ?_⟩
  unfold parameterProximity parameterHeight parameterSectionNorm
  rw [hcast,hlog]
  ring

/-- Compactness supplies a global lower normalization of proximity, even
arbitrarily near a root. No nonvanishing hypothesis on the compact carrier. -/
theorem parameter_proximity_lower : ∃ C : ℝ, ∀ s : PrimitiveSmoothParameter,
    -C ≤ parameterProximity s := by
  obtain ⟨z,hz,hmax⟩ := PrymAllRational.unitCircle_compact.exists_isMaxOn
    (show PrymAllRational.unitCircle.Nonempty from ⟨(1,0),by norm_num [PrymAllRational.unitCircle]⟩)
    boundaryHomogeneousValue_continuous.abs.continuousOn
  let M := max 1 |boundaryHomogeneousValue z.1 z.2|
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.log M, ?_⟩
  intro s
  have hv : (0:ℝ) < s.val.2 := by exact_mod_cast s.property.1
  have hR := radialLength_pos (Or.inr hv.ne' : (s.val.1:ℝ) ≠ 0 ∨ (s.val.2:ℝ) ≠ 0)
  have hdir : unitRepresentative (s.val.1:ℝ) (s.val.2:ℝ) ∈ PrymAllRational.unitCircle :=
    unitRepresentative_unit hR
  have hb : parameterSectionNorm s ≤ M :=
    (hmax hdir).trans (le_max_right _ _)
  have hp := parameterSectionNorm_pos_and_log s
  rw [hp.2]
  have hl := Real.log_le_log hp.1 hb
  linarith

/-- A single fixed normalization avoids artificial log L singularities
on the smooth parameter region. It does not change any height-rate limit. -/
def proximityNormalizationConstant : ℝ := Classical.choose parameter_proximity_lower+1

def normalizedParameterProximity (s : PrimitiveSmoothParameter) : ℝ :=
  parameterProximity s+proximityNormalizationConstant

theorem normalizedParameterProximity_ge_one (s : PrimitiveSmoothParameter) :
    1 ≤ normalizedParameterProximity s := by
  have h := Classical.choose_spec parameter_proximity_lower s
  unfold normalizedParameterProximity proximityNormalizationConstant
  linarith

def integerParameter (n : ℕ) : PrimitiveSmoothParameter :=
  ⟨((n+12:ℤ),1),by simpa [integerBoundary] using integerBoundary_ne_zero n⟩

def pellParameter (n : ℕ) : PrimitiveSmoothParameter :=
  ⟨((pell n).2,(pell n).1),
    (pell_positive n).1,pell_primitive n,boundaryCoordinate_ne_zero n⟩

theorem integerParameter_height (n : ℕ) : parameterHeight (integerParameter n) = integerHeight n := by
  simp [parameterHeight,integerParameter,integerHeight]

theorem pellParameter_height (n : ℕ) : parameterHeight (pellParameter n) = pellHeight n := rfl

theorem integerParameter_proximity (n : ℕ) :
    parameterProximity (integerParameter n) = integerSectionProximity n := by
  simp [parameterProximity,parameterHeight,integerParameter,integerHeight,integerSectionProximity,integerBoundary]

theorem pellParameter_proximity (n : ℕ) :
    parameterProximity (pellParameter n) = pellSectionProximity n := rfl

theorem integerParameter_cofinal : Tendsto integerParameter atTop rationalHeightFilter := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,integerParameter_height] using integerHeight_atTop

theorem pellParameter_cofinal : Tendsto pellParameter atTop rationalHeightFilter := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,pellParameter_height] using pellHeight_atTop

instance rationalHeightFilter_neBot : NeBot rationalHeightFilter := integerParameter_cofinal.neBot

theorem integerParameter_proximity_rate :
    Tendsto (fun n => parameterProximity (integerParameter n)/parameterHeight (integerParameter n))
      atTop (𝓝 (0:ℝ)) := by
  simpa [integerParameter_proximity,integerParameter_height] using integer_proximity_rate

theorem pellParameter_proximity_rate :
    Tendsto (fun n => parameterProximity (pellParameter n)/parameterHeight (pellParameter n))
      atTop (𝓝 (2:ℝ)) := pell_proximity_rate

theorem integerParameter_normalized_proximity_rate :
    Tendsto (fun n => normalizedParameterProximity (integerParameter n)/parameterHeight (integerParameter n))
      atTop (𝓝 (0:ℝ)) := by
  have hc := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ => le_refl proximityNormalizationConstant))
    (Eventually.of_forall (fun _ => le_refl proximityNormalizationConstant)) integerHeight_atTop
  have h := integerParameter_proximity_rate.add hc
  simpa [normalizedParameterProximity,add_div,integerParameter_height] using h

theorem pellParameter_normalized_proximity_rate :
    Tendsto (fun n => normalizedParameterProximity (pellParameter n)/parameterHeight (pellParameter n))
      atTop (𝓝 (2:ℝ)) := by
  have hc := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ => le_refl proximityNormalizationConstant))
    (Eventually.of_forall (fun _ => le_refl proximityNormalizationConstant)) pellHeight_atTop
  have h := pellParameter_proximity_rate.add hc
  simpa [normalizedParameterProximity,add_div,pellParameter_height] using h

end ArithCoh.Parshin.PrymRothSlope
