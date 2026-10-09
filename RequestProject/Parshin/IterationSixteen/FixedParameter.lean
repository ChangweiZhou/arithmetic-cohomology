import RequestProject.Parshin.IterationFifteen

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen IterationFourteen IterationFifteen

def parameter : ℕ := 10031
def candidateNatural : ℕ := 278537663119442642741297307285782794475636820681644954668
def badPrimes : Fin 10 → ℕ := ![2,7,79,127,1297,1433,2029,1241957,77878579,131159911]
def badPrimeSet : Finset ℕ := {2,7,79,127,1297,1433,2029,1241957,77878579,131159911}

theorem parameter_factorization : parameter=7*1433 ∧ parameter+2=79*127 := by decide
theorem parameterQ_factorization : parameterQ (parameter:ℤ)=1297*1241957 := by decide
theorem parameterA_factorization : parameterA (parameter:ℤ)=2029*77878579*131159911 := by decide

theorem bad_primes_prime (i : Fin 10) : (badPrimes i).Prime := by
  fin_cases i <;> norm_num [badPrimes]

theorem bad_primes_distinct : Function.Injective badPrimes := by decide

theorem candidate_cast {R : Type*} [CommRing R] :
    discriminantCandidate (parameter:R)=(candidateNatural:R) := by
  norm_num [discriminantCandidate,parameterQ,parameterA,parameter,candidateNatural]

theorem candidate_factorization : candidateNatural=
    2^2*7*79*127*1297*1433*2029^2*1241957*77878579^2*131159911^2 := by decide

/-- This is a certificate for prime divisors of the candidate integer,
not an identification of an arithmetic boundary with that candidate. -/
theorem prime_divisor_listed {p : ℕ} (hp : p.Prime) (hd : p∣candidateNatural) :
    p∈badPrimeSet := by
  rw [candidate_factorization] at hd
  simp only [hp.dvd_mul,hp.prime.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)] at hd
  have heq {q : ℕ} (hq : q.Prime) (h : p∣q) : p=q :=
    ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h
  all_goals
    have h := heq (by norm_num) h
    simp [badPrimeSet,h]

/-- No unlisted residue characteristic has any actual homogeneous critical
vector, even over extension fields. No plane-resultant theorem is assumed. -/
theorem nonlisted_no_homogeneous_critical {p : ℕ} (hp : p.Prime)
    {K : Type*} [Field K] [CharP K p] (hn : p∉badPrimeSet)
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hf : smoothing (parameter:K) x y z=0)
    (hx : smoothingDx (parameter:K) x y z=0)
    (hy : smoothingDy (parameter:K) x y z=0)
    (hz : nodeDz x y z=0) : False := by
  have h2 : (2:K)≠0 := by
    change ¬((2:ℕ):K)=0
    rw [CharP.cast_eq_zero_iff K p 2]
    intro hd
    have he := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd
    exact hn (by simp [badPrimeSet,← he])
  have hd := homogeneous_critical_candidate_zero h2 hnz hf hx hy hz
  rw [candidate_cast] at hd
  exact hn (prime_divisor_listed hp ((CharP.cast_eq_zero_iff K p candidateNatural).mp hd))

end ArithCoh.Parshin.IterationSixteen
