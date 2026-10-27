import GateAFiniteThetaPowerFaithfulness

/-! SOURCE ONLY. Explicit even-weight theta-coefficient representatives of
EVERY actual target coordinate polynomial. This is the missing finite-input
step for injectivity of the actual power-map algebra, not a rationality premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaPolynomialSections
open TateCurvesTheta Polynomial
open GateAFiniteThetaMonomialFamilies GateAFiniteThetaCoordinateSpan
open GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def monomialSection (T : TateParameter K) (k i e : ℕ) (h : 2*i+3*e ≤ k) : Space T k := by
  refine ⟨monomialCoeff T i e (k-(2*i+3*e)),?_⟩
  have he : 2*i+3*e+(k-(2*i+3*e))=k := by omega
  change T.IsWeightFamily k (multiplier T^k) (monomialCoeff T i e (k-(2*i+3*e)))
  simpa only [he] using monomial_weight T i e (k-(2*i+3*e))

lemma normalized_monomialSection (T : TateParameter K) (k i e : ℕ)
    (h : 2*i+3*e ≤ k) (u : OffOrbit T) :
    normalizedEvaluation T k (monomialSection T k i e h) u = T.X u.1^i*T.Y u.1^e := by
  change (∑' j : ℤ, monomialCoeff T i e (k-(2*i+3*e)) j*(u.1 : K)^j) /
    T.theta (-u.1)^k = _
  rw [monomial_value T i e (k-(2*i+3*e)) u.1 u.2,
    show 2*i+3*e+(k-(2*i+3*e))=k by omega]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (T.theta_neg_ne_zero u.2))

/-- Construct the coefficients from the actual p(x)+q(x)y representation;
the chosen even weight is bounded explicitly, not postulated. -/
theorem exists_even_polynomialSection (T : TateParameter K) (h12 : (12 : K) ≠ 0)
    (r : WeierstrassCurve.Affine.CoordinateRing (Curve T)) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Space T (2*n),
      normalizedEvaluation T (2*n) f = evaluationAlg T h12 r := by
  obtain ⟨p,q,hpq⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq r
  let n := p.natDegree+q.natDegree+4
  have hpdeg (i : p.support) : 2*(i : ℕ)+3*0 ≤ 2*n := by
    have hi := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp i.2)
    dsimp [n]
    omega
  have hqdeg (i : q.support) : 2*(i : ℕ)+3*1 ≤ 2*n := by
    have hi := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp i.2)
    dsimp [n]
    omega
  let fp : Space T (2*n) := ∑ i : p.support,
    p.coeff i • monomialSection T (2*n) i 0 (hpdeg i)
  let fq : Space T (2*n) := ∑ i : q.support,
    q.coeff i • monomialSection T (2*n) i 1 (hqdeg i)
  refine ⟨n,by dsimp [n]; omega,fp+fq,?_⟩
  funext u
  have hPeval : (∑ i : p.support, p.coeff i*T.X u.1^(i : ℕ)) = p.eval (T.X u.1) := by
    calc
      _ = ∑ i ∈ p.support, p.coeff i*T.X u.1^i :=
        Finset.sum_coe_sort (s := p.support) (f := fun i : ℕ => p.coeff i*T.X u.1^i)
      _ = p.eval (T.X u.1) := by rw [Polynomial.eval_eq_sum]; rfl
  have hQeval : (∑ i : q.support, q.coeff i*T.X u.1^(i : ℕ)) = q.eval (T.X u.1) := by
    calc
      _ = ∑ i ∈ q.support, q.coeff i*T.X u.1^i :=
        Finset.sum_coe_sort (s := q.support) (f := fun i : ℕ => q.coeff i*T.X u.1^i)
      _ = q.eval (T.X u.1) := by rw [Polynomial.eval_eq_sum]; rfl
  change normalizedEvaluation T (2*n) (fp+fq) u = evaluationAlg T h12 r u
  rw [map_add,Pi.add_apply]
  dsimp [fp,fq]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    normalized_monomialSection,pow_zero,mul_one,pow_one]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hPevalAttach : (∑ i ∈ p.support.attach, p.coeff i*T.X u.1^(i : ℕ)) = p.eval (T.X u.1) := by
    simpa only [Finset.univ_eq_attach] using hPeval
  have hQevalAttach : (∑ i ∈ q.support.attach, q.coeff i*T.X u.1^(i : ℕ)) = q.eval (T.X u.1) := by
    simpa only [Finset.univ_eq_attach] using hQeval
  rw [hPevalAttach,hQevalAttach]
  change p.eval (T.X u.1)+q.eval (T.X u.1)*T.Y u.1 = evaluation T h12 r u
  rw [← evaluation_basis T h12 p q u,hpq]

end Iut.SourceFaithful.GateAFiniteThetaPolynomialSections
#print axioms Iut.SourceFaithful.GateAFiniteThetaPolynomialSections.normalized_monomialSection
#print axioms Iut.SourceFaithful.GateAFiniteThetaPolynomialSections.exists_even_polynomialSection
