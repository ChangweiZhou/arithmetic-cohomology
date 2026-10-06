module
public import RequestProject.Parshin.Tangential.Arithmetic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Tangential
open ArithCoh.Parshin.ModuliChart ArithCoh.Parshin.Horikawa

/-- Horizontal support is the specified tangential bad divisor G, not the
whole curve discriminant. The local inequality is obtained by the preceding
mixed coefficient domination, Cartier effectivity, and trait-pullback proofs. -/
structure HorizontalData (W : Type*) (N g : ℤ) where
  primes : Finset ℕ
  places : ℕ → Finset W
  ram : ℕ → W → ℝ
  residue : ℕ → W → ℝ
  order : ℕ → W → ℝ
  vertical : ℕ → ℝ
  horizontal : ℝ
  degree : ℝ
  degree_pos : 0 < degree
  horizontal_nonneg : 0 ≤ horizontal
  vertical_nonneg : ∀ p ∈ primes, 0 ≤ vertical p
  residue_nonneg : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ residue p w
  order_nonneg : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ order p w
  prime : ∀ p ∈ primes, p.Prime
  coverage : N.natAbs.primeFactors ⊆ primes
  bad_coverage : g.natAbs.primeFactors ⊆ primes
  degree_identity : ∀ p ∈ primes, ∑ w ∈ places p, ram p w*residue p w = degree
  trait_bound : ∀ p ∈ primes, ∀ w ∈ places p,
    |order p w-ram p w*(padicValInt p N:ℝ)| ≤
      (horizontal*(padicValInt p g:ℝ)+vertical p)*ram p w

def HorizontalData.mass {W : Type*} {N g : ℤ} (i : HorizontalData W N g) : ℝ :=
  finiteMass i.primes i.places i.residue i.order i.degree

def HorizontalData.budget {W : Type*} {N g : ℤ} (i : HorizontalData W N g) : ℝ :=
  ∑ p ∈ i.primes, i.vertical p*Real.log p

theorem horizontal_comparison {W : Type*} {N g : ℤ} (i : HorizontalData W N g) :
    |i.mass-Real.log (|(N:ℝ)|)| ≤ i.horizontal*Real.log |(g:ℝ)|+i.budget :=
  horizontal_normalized_comparison i.primes i.places i.degree_pos i.horizontal_nonneg
    i.vertical_nonneg i.residue_nonneg i.prime i.coverage i.bad_coverage i.degree_identity i.trait_bound rfl

theorem horizontal_mass_nonnegative {W : Type*} {N g : ℤ} (i : HorizontalData W N g) : 0 ≤ i.mass :=
  finite_mass_nonnegative i.primes i.places i.residue i.order i.degree_pos i.prime i.residue_nonneg i.order_nonneg

theorem boundary_pair_log {u v m n : ℤ} (hv : 0 < v) (hn : 0 < n)
    (hs : |(u:ℝ)/(v:ℝ)| ≤ 1/4) (ha : |(m:ℝ)/(n:ℝ)| ≤ 1) :
    Real.log |((P u v m n)^2:ℤ)| = 8*Real.log (v:ℝ)+4*Real.log (n:ℝ)+
      2*Real.log (shape ((u:ℝ)/(v:ℝ)) ((m:ℝ)/(n:ℝ))) := by
  push_cast
  rw [Real.log_abs,Real.log_pow]
  norm_num
  rw [← Real.log_abs]
  exact boundary_log hv hn hs ha

structure BandPair where
  u : ℤ
  v : ℤ
  m : ℤ
  n : ℤ
  u_ne : u ≠ 0
  v_pos : 0 < v
  n_pos : 0 < n
  normal_primitive : Int.gcd u v = 1
  tangent_primitive : Int.gcd m n = 1
  normal_band : |(u:ℝ)/(v:ℝ)| ≤ 1/4
  tangent_band : |(m:ℝ)/(n:ℝ)| ≤ 1

theorem band_boundary_nonzero (z : BandPair) : P z.u z.v z.m z.n ≠ 0 := by
  have hv : (0:ℝ) < z.v := by exact_mod_cast z.v_pos
  have hn : (0:ℝ) < z.n := by exact_mod_cast z.n_pos
  have hp : 0 < shape ((z.u:ℝ)/(z.v:ℝ)) ((z.m:ℝ)/(z.n:ℝ)) := by
    have h := shape_bounds z.normal_band z.tangent_band; linarith [h.2.2.2.2.1]
  have hP : (0:ℝ) < (P z.u z.v z.m z.n:ℝ) := by rw [rational_shape z.v_pos z.n_pos]; positivity
  exact_mod_cast hP.ne'

theorem band_bad_nonzero (z : BandPair) : G z.m z.n ≠ 0 := by
  have hn : (0:ℝ) < z.n := by exact_mod_cast z.n_pos
  have ha : ((z.m:ℝ)/(z.n:ℝ))^2 ≤ 1 := by
    nlinarith [sq_abs ((z.m:ℝ)/(z.n:ℝ)),abs_nonneg ((z.m:ℝ)/(z.n:ℝ)),z.tangent_band]
  intro hh
  have he : (z.m:ℝ)^2-4*(z.n:ℝ)^2 = 0 := by
    have hg : (z.n:ℝ)*((z.m:ℝ)^2-4*(z.n:ℝ)^2) = 0 := by exact_mod_cast hh
    exact (mul_eq_zero.mp hg).resolve_left hn.ne'
  have hm : ((z.m:ℝ)/(z.n:ℝ))^2 = 4 := by rw [div_pow]; apply (div_eq_iff (pow_ne_zero 2 hn.ne')).mpr; linarith
  linarith
end ArithCoh.Parshin.Tangential
