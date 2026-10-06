module
public import RequestProject.Parshin.Transition.Asymptotics
public import RequestProject.Parshin.Transition.Geometry
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Transition
open ArithCoh.Parshin.Horikawa

/-- Local data from a specified divisor pair on a fixed comparison model.
No global comparison or final height inequality is a field. -/
structure PairData (W : Type*) (N : ℤ) where
  primes : Finset ℕ
  places : ℕ → Finset W
  ram : ℕ → W → ℝ
  residue : ℕ → W → ℝ
  order : ℕ → W → ℝ
  cost : ℕ → ℝ
  degree : ℝ
  degree_pos : 0 < degree
  cost_nonneg : ∀ p ∈ primes, 0 ≤ cost p
  order_nonneg : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ order p w
  residue_nonneg : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ residue p w
  prime : ∀ p ∈ primes, p.Prime
  coverage : N.natAbs.primeFactors ⊆ primes
  degree_identity : ∀ p ∈ primes, ∑ w ∈ places p, ram p w*residue p w = degree
  trait_bound : ∀ p ∈ primes, ∀ w ∈ places p,
    |order p w-ram p w*(padicValInt p N:ℝ)| ≤ cost p*ram p w

def PairData.mass {W : Type*} {N : ℤ} (i : PairData W N) : ℝ :=
  ∑ p ∈ i.primes, ((∑ w ∈ i.places p, i.order p w*i.residue p w)/i.degree)*Real.log p

def PairData.budget {W : Type*} {N : ℤ} (i : PairData W N) : ℝ :=
  ∑ p ∈ i.primes, i.cost p*Real.log p

theorem pair_comparison {W : Type*} {N : ℤ} (i : PairData W N) :
    |i.mass-Real.log (|(N:ℝ)|)| ≤ i.budget :=
  finite_pair i.primes i.places i.degree_pos i.cost_nonneg i.residue_nonneg i.prime
    i.coverage i.degree_identity i.trait_bound rfl

theorem pair_nonnegative {W : Type*} {N : ℤ} (i : PairData W N) : 0 ≤ i.mass :=
  finite_mass_nonnegative i.primes i.places i.residue i.order i.degree_pos i.prime
    i.residue_nonneg i.order_nonneg

structure PrimitivePair where
  u : ℤ
  v : ℤ
  u_ne : u ≠ 0
  v_pos : 0 < v
  coprime : Int.gcd u v = 1

def pellPair (n : ℕ) : PrimitivePair where
  u := (pell n).2
  v := (pell n).1
  u_ne := (pell_positive n).2.ne'
  v_pos := (pell_positive n).1
  coprime := pell_primitive n

/-- Uniform bounds from three local divisor comparisons and a corrected
continuous metric on a complete compact parameter space. -/
theorem uniform_family {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (contact : (z : PrimitivePair) → PairData W z.u)
    (boundary : (z : PrimitivePair) → PairData W ((P z.u z.v)^2))
    (separating : PrimitivePair → PairData W 1)
    (point : PrimitivePair → X) {R : X → ℝ} (hR : Continuous R)
    {a : ℝ} (ha : a^2 = 1/2) (e Φ : PrimitivePair → ℝ)
    (hmetric : ∀ z, Φ z = 4/3*ell z.u z.v 0+2/9*(ell z.u z.v a+ell z.u z.v (-a))+R (point z))
    (hintrinsic : ∀ z, e z = 1/3*(boundary z).mass+3*(separating z).mass+4/3*(contact z).mass+Φ z)
    {CH C0 C1 : ℝ} (hH : ∀ z, (contact z).budget ≤ CH)
    (h0 : ∀ z, (boundary z).budget ≤ C0) (h1 : ∀ z, (separating z).budget ≤ C1) :
    ∃ Ce : ℝ, ∀ z,
      |e z-(4/9*Real.log |(A z.u z.v:ℝ)|+14/9*Real.log (B z.u z.v:ℝ))| ≤ Ce ∧
      (contact z).mass ≤ 1/4*(boundary z).mass+CH+C0/4 ∧
      e z ≤ 7/9*((boundary z).mass+(separating z).mass)+Ce+7/9*(C0+C1) ∧
      4*Real.log (max |(z.u:ℝ)| (z.v:ℝ))-C0 ≤ (boundary z).mass := by
  obtain ⟨CR,hCR⟩ := corrected_uniform_bound hR
  let Ce := C0/3+3*C1+4/3*CH+CR+2/9*Real.log 3+8/9*Real.log 2
  refine ⟨Ce,?_⟩
  intro z
  have hc := (pair_comparison (contact z)).trans (hH z)
  have hb := (pair_comparison (boundary z)).trans (h0 z)
  rw [boundary_pair_log z.u_ne z.v_pos] at hb
  have hs := (pair_comparison (separating z)).trans (h1 z)
  norm_num at hs
  let rH := (contact z).mass-Real.log |(z.u:ℝ)|
  let r0 := (boundary z).mass-2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))
  let r1 := (separating z).mass
  have hh : (contact z).mass = Real.log |(z.u:ℝ)|+rH := by dsimp [rH]; ring
  have hd : (boundary z).mass = 2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))+r0 := by dsimp [r0]; ring
  have hdP : (boundary z).mass = 2*Real.log |(P z.u z.v:ℝ)|+r0 := by rw [log_factorization z.u_ne z.v_pos]; exact hd
  have hf := global_formula z.u_ne z.v_pos ha (hintrinsic z) hdP rfl hh (hmetric z) hb hs hc (hCR (point z))
  have hcp := contact_and_properness z.u_ne z.v_pos hh hd hc hb
  refine ⟨hf,hcp.1,?_,hcp.2⟩
  apply endpoint_bound (M := Real.log |(A z.u z.v:ℝ)|) (N := Real.log (B z.u z.v:ℝ)) (re := e z-(4/9*Real.log |(A z.u z.v:ℝ)|+14/9*Real.log (B z.u z.v:ℝ))) (r0 := r0) (r1 := r1)
  · ring
  · dsimp [r1]; linarith
  · exact (logarithmic_bounds z.u_ne z.v_pos).1
  · exact hf
  · exact hb
  · exact hs
end ArithCoh.Parshin.Transition
