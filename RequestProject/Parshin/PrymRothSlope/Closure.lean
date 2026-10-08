import RequestProject.Parshin.PrymRothSlope.Proximity
import RequestProject.Parshin.PrymRothSlope.Slopes
import RequestProject.Parshin.PrymRothSlope.Pencil
import RequestProject.Parshin.PrymRothSlope.RationalParameters

/-!
The actual parameter-space endpoint witnesses are combined with independent
numerical Noether and Hodge/delta/finite-boundary comparisons. A final
arithmetic W or W/D bound is never an input. Rootwise approximation gives
the proximity budget through the finite-root theorem; its geometric and
Roth producers are distinguished from the arithmetic metric inputs.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators

namespace ArithCoh.Parshin.PrymRothSlope

/-- Exact liminf and limsup on the actual rational height filter. The
Pell/integer cofinality and their proximity limits are already proved. -/
theorem actual_sharp_endpoints_from_proximity
    {h W D delta : PrimitiveSmoothParameter → ℝ} {constant Ch CD CF : ℝ}
    (hNoether : ∀ s, 12*h s = W s+D s+delta s+constant)
    (hh : ∀ s, |h s-(3*parameterHeight s-(1/2:ℝ)*Real.log (normalizedParameterProximity s))| ≤ Ch)
    (hd : ∀ s, |D s-(26*parameterHeight s-normalizedParameterProximity s)| ≤ CD)
    (hf : ∀ s, |delta s-((11/9:ℝ)*normalizedParameterProximity s-
      6*Real.log (normalizedParameterProximity s))| ≤ CF)
    (hProximity : ∀ eps > (0:ℝ), ∃ C : ℝ, ∀ s,
      normalizedParameterProximity s ≤ (2+eps)*parameterHeight s+C) :
    liminf (fun s => W s/D s) rationalHeightFilter = (5/13:ℝ) ∧
    limsup (fun s => W s/D s) rationalHeightFilter = (43/108:ℝ) := by
  have hCL (s : PrimitiveSmoothParameter) : -(0:ℝ) ≤ normalizedParameterProximity s := by
    have h := normalizedParameterProximity_ge_one s
    linarith
  have hw (s : PrimitiveSmoothParameter) :
      |W s-(10*parameterHeight s-(2/9:ℝ)*normalizedParameterProximity s)| ≤
        12*Ch+CD+CF+|constant| := by
    have he := pencil_noether_error (a := 3) (N := 26) (g := 3)
      (by norm_num) (hNoether s) (hh s) (hd s) (by norm_num; exact hf s)
    norm_num at he
    exact he
  exact ratio_sharp_endpoints parameterHeight_atTop hd hw hCL hProximity
    integerParameter pellParameter integerParameter_cofinal pellParameter_cofinal
    integerParameter_normalized_proximity_rate pellParameter_normalized_proximity_rate

/-- The finite-root machine produces the needed proximity budget from
individual distance estimates. No final budget or ratio is a premise. -/
theorem actual_sharp_endpoints_from_rootwise
    {ι X : Type*} [MetricSpace X] (roots : Finset ι) (root : ι → X)
    (point : PrimitiveSmoothParameter → X) {A : ℝ} (hA : 0 < A)
    (hDistinct : ∀ i ∈ roots, ∀ j ∈ roots, i ≠ j → root i ≠ root j)
    (hSection : ∀ s, A*(∏ i ∈ roots, dist (point s) (root i)) ≤ parameterSectionNorm s)
    (hApprox : ∀ eps > (0:ℝ), ∃ c : ι → ℝ,
      (∀ i ∈ roots, 0 < c i) ∧ ∀ s i, i ∈ roots →
        c i*Real.exp (-((2+eps)*parameterHeight s)) ≤ dist (point s) (root i))
    {h W D delta : PrimitiveSmoothParameter → ℝ} {constant Ch CD CF : ℝ}
    (hNoether : ∀ s, 12*h s = W s+D s+delta s+constant)
    (hh : ∀ s, |h s-(3*parameterHeight s-(1/2:ℝ)*Real.log (normalizedParameterProximity s))| ≤ Ch)
    (hd : ∀ s, |D s-(26*parameterHeight s-normalizedParameterProximity s)| ≤ CD)
    (hf : ∀ s, |delta s-((11/9:ℝ)*normalizedParameterProximity s-
      6*Real.log (normalizedParameterProximity s))| ≤ CF) :
    liminf (fun s => W s/D s) rationalHeightFilter = (5/13:ℝ) ∧
    limsup (fun s => W s/D s) rationalHeightFilter = (43/108:ℝ) := by
  apply actual_sharp_endpoints_from_proximity hNoether hh hd hf
  intro eps heps
  obtain ⟨c,hc,hcApprox⟩ := hApprox eps heps
  obtain ⟨B,hB⟩ := finite_root_section_proximity_bound roots root point
    parameterHeight parameterSectionNorm (by linarith : 0 ≤ 2+eps) hA
    parameterHeight_nonneg hDistinct c hc hcApprox hSection
  refine ⟨B+proximityNormalizationConstant,?_⟩
  intro s
  have hl := (hB s).2
  rw [← (parameterSectionNorm_pos_and_log s).2] at hl
  unfold normalizedParameterProximity
  linarith

/-- The fixed-pencil numerical criterion uses one proximity exponent,
with all uniform arithmetic comparison errors retained explicitly. -/
theorem fixed_pencil_half_epsilon_bound
    {Q : Type*} {H L h W D delta : Q → ℝ}
    {a N chi k2 c2 constant Ch CD CF C : ℝ}
    (ha : a = chi+2) (hN : N = c2+8) (hSurfaceNoether : 12*chi=k2+c2)
    (hSurface : k2 ≤ 3*c2) (hHeight : ∀ q, 0 ≤ H q)
    (hProximity : ∀ q, L q ≤ (5/2:ℝ)*H q+C)
    (hNoether : ∀ q, 12*h q=W q+D q+delta q+constant)
    (hh : ∀ q, |h q-(a*H q-(1/2:ℝ)*Real.log (L q))| ≤ Ch)
    (hd : ∀ q, |D q-(N*H q-L q)| ≤ CD)
    (hf : ∀ q, |delta q-((11/9:ℝ)*L q-6*Real.log (L q))| ≤ CF) :
    ∀ q, W q ≤ 3*D q-(19/18:ℝ)*H q+(25/9:ℝ)*C+
      (12*Ch+CD+CF+|constant|)+3*CD := by
  have hbudget := genus_three_surface_budget ha hN hSurfaceNoether hSurface
  intro q
  have hw := pencil_noether_error (g := 3) (by norm_num) (hNoether q)
    (hh q) (hd q) (by norm_num; exact hf q)
  norm_num at hw
  exact genus_three_half_epsilon_upper (hHeight q) hbudget (hProximity q) hw (hd q)

end ArithCoh.Parshin.PrymRothSlope
