module
public import RequestProject.Parshin.PrymPair.Integral
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymPair

def branchProduct {R : Type*} [CommRing R] (a : Fin 8 → R) : R :=
  ∏ i : Fin 8, ∏ j ∈ Finset.univ.filter (fun j => i<j), (a i-a j)

theorem branch_units {R : Type*} [CommRing R] (a : Fin 8 → R)
    (h : IsUnit (branchProduct a)) : ∀ i j, i ≠ j → IsUnit (a i-a j) := by
  have hi (i j : Fin 8) (hij : i<j) : IsUnit (a i-a j) := by
    have houter := IsUnit.prod_univ_iff.mp h i
    exact IsUnit.prod_iff.mp houter j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hi i j hlt
  · have hh := (hi j i hgt).neg
    simpa only [neg_sub] using hh

theorem chart_invertibility {R : Type*} [CommRing R] (a : Fin 8 → R)
    (h : IsUnit (branchProduct a)) : IsUnit (branchMatrix a) :=
  ring_invertibility a (branch_units a h)

theorem branch_product_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin 8 → R) : f (branchProduct a)=branchProduct (fun i => f (a i)) := by
  simp [branchProduct,map_prod,map_sub]

abbrev BranchBase := MvPolynomial (Fin 8) ℤ
def smoothChartElement : BranchBase := 2*branchProduct (fun i => MvPolynomial.X i)
abbrev SmoothBranchChart := Localization.Away smoothChartElement

def universalBranches (i : Fin 8) : SmoothBranchChart :=
  algebraMap BranchBase SmoothBranchChart (MvPolynomial.X i)

theorem universal_chart_two_unit : IsUnit (2 : SmoothBranchChart) := by
  have hh := IsLocalization.Away.algebraMap_isUnit (S := SmoothBranchChart) smoothChartElement
  change IsUnit (algebraMap BranchBase SmoothBranchChart (2*branchProduct (fun i => MvPolynomial.X i))) at hh
  rw [map_mul] at hh
  simpa only [map_ofNat] using (IsUnit.mul_iff.mp hh).1

theorem universal_chart_branch_units : IsUnit (branchProduct universalBranches) := by
  have hh := IsLocalization.Away.algebraMap_isUnit (S := SmoothBranchChart) smoothChartElement
  change IsUnit (algebraMap BranchBase SmoothBranchChart (2*branchProduct (fun i => MvPolynomial.X i))) at hh
  rw [map_mul,branch_product_map] at hh
  exact (IsUnit.mul_iff.mp hh).2

/-- The actual matrix is invertible over Z[1/2,a_i,Delta^{-1}], represented
by localization at 2*Delta. Geometry of the relative curve and cover
families remains the explicit standard realization input. -/
theorem universal_integral_isomorphism : IsUnit (branchMatrix universalBranches) :=
  chart_invertibility universalBranches universal_chart_branch_units
end ArithCoh.Parshin.PrymPair
