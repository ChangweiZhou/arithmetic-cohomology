module
public import RequestProject.Parshin.OcticPrym.Endpoints
public import RequestProject.Parshin.OcticPrym.Compact
public import RequestProject.Parshin.OcticPrym.Frames
public import RequestProject.Parshin.OcticPrym.Isogeny
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace ArithCoh.Parshin.OcticPrym

/-- Standard realization of the computed pairs on a fixed common model.
Finite errors are trait orders controlled by fixed vertical coefficients.
The compact metric is the corrected primitive quotient metric, not the two
singular full Hodge metrics separately. No final height or discriminant
comparison is a field of this structure. -/
structure Realization (W X : Type*) [TopologicalSpace X] where
  finiteH : Parameter → FiniteData W 1
  finite0 : (z : Parameter) → FiniteData W (B z.u z.v)
  finite1 : Parameter → FiniteData W 1
  cH : ℕ →₀ ℝ
  c0 : ℕ →₀ ℝ
  c1 : ℕ →₀ ℝ
  cH_nonneg : ∀ p, 0 ≤ cH p
  c0_nonneg : ∀ p, 0 ≤ c0 p
  c1_nonneg : ∀ p, 0 ≤ c1 p
  hlocal : ∀ z p, ∀ hp : p ∈ (finiteH z).primes, ∀ w ∈ (finiteH z).places p,
    |(finiteH z).order p w| ≤ cH p*(finiteH z).ram p w
  dlocal : ∀ z p, ∀ hp : p ∈ (finite0 z).primes, ∀ w ∈ (finite0 z).places p,
    |(finite0 z).order p w-(finite0 z).ram p w*(padicValInt p (B z.u z.v):ℝ)| ≤ c0 p*(finite0 z).ram p w
  slocal : ∀ z p, ∀ hp : p ∈ (finite1 z).primes, ∀ w ∈ (finite1 z).places p,
    |(finite1 z).order p w| ≤ c1 p*(finite1 z).ram p w
  separating_nonneg : ∀ z, 0 ≤ (finite1 z).mass
  metric : X → ℝ
  metric_continuous : Continuous metric
  metric_positive : ∀ x, 0 < metric x
  point : Parameter → X
  hP : Parameter → ℝ
  hY : Parameter → ℝ
  hC : Parameter → ℝ
  arithmetic_degree : ∀ z, 4*(hY z-hC z)-H z = (finiteH z).mass+Real.log (metric (point z))
  isogeny_forward : ∀ z, hP z+hC z-hY z ≤ Real.log 64/2
  isogeny_reverse : ∀ z, hY z-(hP z+hC z) ≤ Real.log 64/2

theorem cost_nonnegative {c : ℕ →₀ ℝ} (hc : ∀ p, 0 ≤ c p) : 0 ≤ cost c := by
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hc p) (Real.log_natCast_nonneg p)

/-- Uniform all-place formulas from the local arithmetic degree data.
The extension degree cancels in `finite_comparison`; neither this theorem
nor the realization inserts a final relative inequality. -/
theorem uniform_formulas {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (r : Realization W X) : ∃ CP CD C1 : ℝ, 0 ≤ CP ∧ 0 ≤ CD ∧ 0 ≤ C1 ∧
    ∀ z, |r.hP z-H z/4| ≤ CP ∧
      |(r.finite0 z).mass-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD ∧
      0 ≤ (r.finite1 z).mass ∧ (r.finite1 z).mass ≤ C1 := by
  obtain ⟨CP,hCP,hP⟩ := uniform_prym_height r.finiteH r.cH r.cH_nonneg r.hlocal
    r.metric r.metric_continuous r.metric_positive r.point r.hP r.hY r.hC
    r.arithmetic_degree r.isogeny_forward r.isogeny_reverse
  have hD := uniform_boundary r.finite0 r.finite1 r.c0 r.c1 r.c0_nonneg r.c1_nonneg
    r.dlocal r.slocal r.separating_nonneg
  exact ⟨CP,cost r.c0,cost r.c1,hCP,cost_nonnegative r.c0_nonneg,
    cost_nonnegative r.c1_nonneg,fun z => ⟨hP z,(hD z).1,(hD z).2⟩⟩

theorem full_formula {δ0 δ1 logB CD C1 : ℝ}
    (hd : |δ0-logB| ≤ CD) (h1 : 0 ≤ δ1) (hu1 : δ1 ≤ C1) :
    |δ0+δ1-logB| ≤ CD+C1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  apply abs_le.mpr; constructor <;> linarith

/-- A single nonnegative constant for both endpoints and both source
boundary conventions, derived from the earlier primitive estimates. -/
theorem uniform_relative {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (r : Realization W X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      (r.finite0 z).mass/12-C ≤ r.hP z ∧ r.hP z ≤ (r.finite0 z).mass/8+C ∧
      ((r.finite0 z).mass+(r.finite1 z).mass)/12-C ≤ r.hP z ∧
      r.hP z ≤ ((r.finite0 z).mass+(r.finite1 z).mass)/8+C := by
  obtain ⟨CP,CD,C1,hCP,hCD,hC1,h⟩ := uniform_formulas r
  let CL := CP+(CD+Real.log 2+C1)/12
  let CU := CP+(CD+Real.log 2)/8
  let C := max (max CL CU) 0
  have hCL : CL ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCU : CU ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C,le_max_right _ _,fun z => ?_⟩
  have hs := relative_bounds z (h z).1 (h z).2.1
  have hf := full_relative_bounds z (h z).1 (h z).2.1 (h z).2.2.1 (h z).2.2.2
  dsimp [CL,CU] at hCL hCU
  exact ⟨by linarith [hs.1],by linarith [hs.2.1],by linarith [hf.1],by linarith [hf.2]⟩

/-- Literal sharp endpoints, including the full stable source discriminant. -/
theorem realized_endpoints {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (r : Realization W X) :
    Filter.liminf (fun z => r.hP z/(r.finite0 z).mass) heightFilter = (1/12:ℝ) ∧
    Filter.limsup (fun z => r.hP z/(r.finite0 z).mass) heightFilter = (1/8:ℝ) ∧
    Filter.liminf (fun z => r.hP z/((r.finite0 z).mass+(r.finite1 z).mass)) heightFilter = (1/12:ℝ) ∧
    Filter.limsup (fun z => r.hP z/((r.finite0 z).mass+(r.finite1 z).mass)) heightFilter = (1/8:ℝ) := by
  obtain ⟨CP,CD,C1,hCP,hCD,hC1,h⟩ := uniform_formulas r
  have hs := family_endpoints (fun z => (h z).1) (fun z => (h z).2.1)
  have hf := family_endpoints (δ0 := fun z => (r.finite0 z).mass+(r.finite1 z).mass)
    (fun z => (h z).1) (fun z => full_formula (h z).2.1 (h z).2.2.1 (h z).2.2.2)
  exact ⟨hs.1,hs.2,hf.1,hf.2⟩

theorem realized_compact {W X T : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (r : Realization W X) (t : T → ℝ) (hc : Continuous t)
    (h0 : ∀ x, t x ≠ 0) (h1 : ∀ x, t x ≠ 1) :
    ∃ C : ℝ, ∀ x z, (z.u:ℝ)/(z.v:ℝ)=t x →
      |r.hP z-(r.finite0 z).mass/12| ≤ C := by
  obtain ⟨CP,CD,C1,hCP,hCD,hC1,h⟩ := uniform_formulas r
  obtain ⟨CK,hK⟩ := compact_product t hc h0 h1
  exact ⟨CP+(CD+CK)/12,fun x z he => compact_comparison z (h z).1 (h z).2.1 (hK x z he)⟩
end ArithCoh.Parshin.OcticPrym
