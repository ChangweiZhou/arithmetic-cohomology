module
public import RequestProject.Parshin.OcticPrym.Arithmetic
public import RequestProject.Parshin.OcticPrym.Geometry
public import RequestProject.Parshin.OcticPrym.Graph
public import RequestProject.Parshin.AllPrime.Normalized
public import RequestProject.Parshin.Absorption.Compact
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.OcticPrym

/-- Trait orders of a specified Cartier pair on the common integral model.
Costs are local vertical coefficient bounds, never final height bounds. -/
structure FiniteData (W : Type*) (N : ℤ) where
  primes : Finset ℕ
  places : ℕ → Finset W
  ram : ℕ → W → ℝ
  residue : ℕ → W → ℝ
  order : ℕ → W → ℝ
  degree : ℝ
  degree_pos : 0 < degree
  prime : ∀ p ∈ primes, p.Prime
  coverage : N.natAbs.primeFactors ⊆ primes
  residue_nonneg : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ residue p w
  degree_identity : ∀ p ∈ primes, ∑ w ∈ places p, ram p w*residue p w=degree

def FiniteData.mass {W : Type*} {N : ℤ} (i : FiniteData W N) : ℝ :=
  ∑ p ∈ i.primes, ((∑ w ∈ i.places p, i.order p w*i.residue p w)/i.degree)*Real.log p

def cost (c : ℕ →₀ ℝ) : ℝ := ∑ p ∈ c.support, c p*Real.log p

theorem fixed_cost {c : ℕ →₀ ℝ} (hc : ∀ p, 0 ≤ c p) (P : Finset ℕ) :
    ∑ p ∈ P, c p*Real.log p ≤ cost c := by
  classical
  have he : ∑ p ∈ P, c p*Real.log p = ∑ p ∈ P ∩ c.support, c p*Real.log p := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro p hp hn
    have hnot : p ∉ c.support := by intro hs; exact hn (Finset.mem_inter.mpr ⟨hp,hs⟩)
    simp [Finsupp.notMem_support_iff.mp hnot]
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro p hp hn
  exact mul_nonneg (hc p) (Real.log_natCast_nonneg p)

theorem finite_comparison {W : Type*} {N : ℤ} (i : FiniteData W N)
    (c : ℕ →₀ ℝ) (hc : ∀ p, 0 ≤ c p)
    (hlocal : ∀ p ∈ i.primes, ∀ w ∈ i.places p,
      |i.order p w-i.ram p w*(padicValInt p N:ℝ)| ≤ c p*i.ram p w) :
    |i.mass-Real.log (|(N:ℝ)|)| ≤ cost c := by
  exact (AllPrime.normalized_comparison i.primes i.places i.degree_pos
    (fun p _ => hc p) i.residue_nonneg i.prime i.coverage i.degree_identity hlocal rfl).trans
    (fixed_cost hc i.primes)

theorem finite_zero_comparison {W : Type*} (i : FiniteData W 1)
    (c : ℕ →₀ ℝ) (hc : ∀ p, 0 ≤ c p)
    (hlocal : ∀ p ∈ i.primes, ∀ w ∈ i.places p,
      |i.order p w| ≤ c p*i.ram p w) : |i.mass| ≤ cost c := by
  simpa using finite_comparison i c hc (by simpa using hlocal)

/-- A positive continuous corrected metric on the complete compact base
produces the archimedean error bound, including all boundary points. -/
theorem metric_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {metric : X → ℝ} (hcont : Continuous metric) (hpos : ∀ x, 0 < metric x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |Real.log (metric x)| ≤ C := by
  obtain ⟨C,hC⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound
    (hcont.log (fun x => (hpos x).ne'))
  exact ⟨max C 0,le_max_right _ _,fun x => (hC x).trans (le_max_left _ _)⟩

theorem quotient_height {hY hC H finite metric CF CM : ℝ}
    (hdegree : 4*(hY-hC)-H=finite+metric)
    (hf : |finite| ≤ CF) (hm : |metric| ≤ CM) :
    |(hY-hC)-H/4| ≤ (CF+CM)/4 := by
  obtain ⟨fl,fu⟩ := abs_le.mp hf; obtain ⟨ml,mu⟩ := abs_le.mp hm
  apply abs_le.mpr; constructor <;> linarith

theorem isogeny_height {hP hY hC : ℝ}
    (hforward : hP+hC-hY ≤ Real.log 64/2)
    (hreverse : hY-(hP+hC) ≤ Real.log 64/2) :
    |hP-(hY-hC)| ≤ 3*Real.log 2 := by
  have hl : Real.log (64:ℝ)=6*Real.log 2 := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]; norm_num
  rw [hl] at hforward hreverse
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem prym_height {hP hY hC H CF CM : ℝ}
    (hiso : |hP-(hY-hC)| ≤ 3*Real.log 2)
    (hquotient : |(hY-hC)-H/4| ≤ (CF+CM)/4) :
    |hP-H/4| ≤ 3*Real.log 2+(CF+CM)/4 := by
  calc
    _ = |(hP-(hY-hC))+((hY-hC)-H/4)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hiso hquotient

/-- The finite comparison and compact metric bound are discharged here.
The only height equation is the arithmetic degree of the specified fourth
power pair; no source-relative inequality is supplied. -/
theorem uniform_prym_height {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (finite : Parameter → FiniteData W 1) (c : ℕ →₀ ℝ) (hc : ∀ p, 0 ≤ c p)
    (hlocal : ∀ z p, ∀ hp : p ∈ (finite z).primes, ∀ w ∈ (finite z).places p,
      |(finite z).order p w| ≤ c p*(finite z).ram p w)
    (metric : X → ℝ) (hcont : Continuous metric) (hpos : ∀ x, 0 < metric x)
    (point : Parameter → X) (hP hY hC : Parameter → ℝ)
    (hdegree : ∀ z, 4*(hY z-hC z)-H z=(finite z).mass+Real.log (metric (point z)))
    (hforward : ∀ z, hP z+hC z-hY z ≤ Real.log 64/2)
    (hreverse : ∀ z, hY z-(hP z+hC z) ≤ Real.log 64/2) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ z, |hP z-H z/4| ≤ CP := by
  obtain ⟨CM,hCM,hmetric⟩ := metric_bound hcont hpos
  let CP := 3*Real.log 2+(cost c+CM)/4
  refine ⟨max CP 0,le_max_right _ _,fun z => ?_⟩
  exact (prym_height (isogeny_height (hforward z) (hreverse z))
    (quotient_height (hdegree z) (finite_zero_comparison (finite z) c hc (hlocal z))
      (hmetric (point z)))).trans (le_max_left _ _)

theorem uniform_boundary {W : Type*}
    (boundary : (z : Parameter) → FiniteData W (B z.u z.v))
    (separating : Parameter → FiniteData W 1) (c0 c1 : ℕ →₀ ℝ)
    (hc0 : ∀ p, 0 ≤ c0 p) (hc1 : ∀ p, 0 ≤ c1 p)
    (hl0 : ∀ z p, ∀ hp : p ∈ (boundary z).primes, ∀ w ∈ (boundary z).places p,
      |(boundary z).order p w-(boundary z).ram p w*(padicValInt p (B z.u z.v):ℝ)| ≤ c0 p*(boundary z).ram p w)
    (hl1 : ∀ z p, ∀ hp : p ∈ (separating z).primes, ∀ w ∈ (separating z).places p,
      |(separating z).order p w| ≤ c1 p*(separating z).ram p w)
    (hnonneg : ∀ z, 0 ≤ (separating z).mass) :
    ∀ z, |(boundary z).mass-Real.log (|(B z.u z.v:ℝ)|)| ≤ cost c0 ∧
      0 ≤ (separating z).mass ∧ (separating z).mass ≤ cost c1 := by
  intro z
  exact ⟨finite_comparison (boundary z) c0 hc0 (hl0 z),hnonneg z,
    (abs_le.mp (finite_zero_comparison (separating z) c1 hc1 (hl1 z))).2⟩
end ArithCoh.Parshin.OcticPrym
