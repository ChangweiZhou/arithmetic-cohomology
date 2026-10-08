import RequestProject.Parshin.PrymAllRational.Results
import RequestProject.Parshin.PrymAllRational.Limits
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymAllRational
open PrymDoubleConicPell PrymFixedModelRealization

theorem RationalPencilInputs.boundary_error (R : RationalPencilInputs)
    (z : ℤ × ℤ) (hz : z ∈ smoothPairs) :
    |R.D z-(26*pairHeight z-R.L (pairUnit z))| ≤ R.CDfin+|Real.log R.A0| := by
  obtain ⟨hr,hunit,hs⟩ := smooth_pair_unit hz
  have ht := boundary_proximity_error (A0 := R.A0) hr hs (R.finite_boundary_comparison z hz)
  simpa only [pairHeight,R.proximity_identification z hz] using ht

theorem RationalPencilInputs.compact_ratio (R : RationalPencilInputs)
    {X : Type*} {l : Filter X} (z : X → ℤ × ℤ)
    (hz : ∀ x, z x ∈ smoothPairs)
    (hH : Tendsto (fun x => pairHeight (z x)) l atTop)
    {CL : ℝ} (hL : ∀ x, |R.L (pairUnit (z x))| ≤ CL) :
    Tendsto (fun x => R.W (z x)/R.D (z x)) l (𝓝 (5/13:ℝ)) := by
  obtain ⟨Cc,C,hh⟩ := R.uniform_bound
  exact compact_ratio_from_correlated_error hH hL
    (fun x => R.boundary_error (z x) (hz x)) (fun x => (hh (z x) (hz x)).1)

def pellPair (n : ℕ) : ℤ × ℤ := ((pell n).2,(pell n).1)

theorem pellPair_smooth (n : ℕ) : pellPair n ∈ smoothPairs := by
  constructor
  · exact pell_primitive n
  · exact ne_of_lt (boundaryCoordinate_negative n)

theorem RationalPencilInputs.pell_ratio (R : RationalPencilInputs) :
    Tendsto (fun n => R.W (pellPair n)/R.D (pellPair n)) atTop (𝓝 (43/108:ℝ)) := by
  obtain ⟨Cc,C,hh⟩ := R.uniform_bound
  apply pell_ratio_from_correlated_error (CD := R.CDfin) (CC := Cc)
  · intro n
    have ht := R.finite_boundary_comparison (pellPair n) (pellPair_smooth n)
    rw [boundary_integer_cast] at ht
    exact ht
  · intro n
    exact (hh (pellPair n) (pellPair_smooth n)).1
end ArithCoh.Parshin.PrymAllRational
