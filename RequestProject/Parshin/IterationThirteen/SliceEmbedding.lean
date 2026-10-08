import RequestProject.Parshin.IterationThirteen.CoefficientDifferential
import RequestProject.Parshin.IterationThirteen.TransverseNode

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen
open MvPolynomial
open ArithCoh.Parshin.FermatQuarticSlice

theorem monomial_exponent {R : Type*} [CommRing R] (a b c : ℕ) :
    (monomial (exponent a b c) (1:R):MvPolynomial (Fin 3) R)=X 0^a*X 1^b*X 2^c := by
  have heq : exponent a b c=Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c := by
    ext i
    fin_cases i <;> simp [exponent]
  rw [heq,monomial_add_single,monomial_add_single,← X_pow_eq_monomial]

/-- The actual nodal smoothing is literally a member of the previously
formalized six-parameter family, not merely an abstract quartic of rank 15. -/
theorem smoothing_in_slice (t : ℚ) :
    (smoothingPolynomial t:Poly)=family ![t,0,0,-1,-1,-1] := by
  simp [smoothingPolynomial,nodePolynomial,family,fermat,slice,mixedExponent,
    Fin.sum_univ_succ,monomial_exponent,smul_eq_C_mul]
  ring

theorem node_in_slice : (nodePolynomial:Poly)=family ![0,0,0,-1,-1,-1] := by
  simpa [smoothingPolynomial] using smoothing_in_slice 0

theorem actual_smoothing_zpartial {R : Type*} [CommRing R] (t x y z : R) :
    eval ![x,y,z] (pderiv 2 (smoothingPolynomial t))=nodeDz x y z := by
  simp [smoothingPolynomial,nodePolynomial,nodeDz,Pi.single_apply]
  ring

theorem reduction_to_node {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (n : ℕ) (hn : 0<n) (x y z : K) :
    smoothing ((p:K)^n) x y z=node x y z ∧
    smoothingDx ((p:K)^n) x y z=nodeDx x y z ∧
    smoothingDy ((p:K)^n) x y z=nodeDy x y z := by
  simp [smoothing,smoothingDx,smoothingDy,CharP.cast_eq_zero K p,zero_pow (ne_of_gt hn)]

/-- The critical-locus result applies to the special fibre of t=p^n
over every residue field and every algebraic extension of it. -/
theorem reduction_critical_classification {K : Type*} [Field K]
    {p : ℕ} [CharP K p] (hp : 7≤p) (n : ℕ) (hn : 0<n)
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hx : smoothingDx ((p:K)^n) x y z=0)
    (hy : smoothingDy ((p:K)^n) x y z=0) (hz : nodeDz x y z=0) : x=y ∧ y=z := by
  obtain ⟨_,ex,ey⟩ := reduction_to_node n hn x y z
  rw [ex] at hx
  rw [ey] at hy
  exact critical_classification_prime hp hnz hx hy hz

end ArithCoh.Parshin.IterationThirteen
