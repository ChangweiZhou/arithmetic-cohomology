import RequestProject.Mumford.SemistableBookkeeping
import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket

/-!
# The actual integral boundary line for the arithmetic Noether correction

For a prime `P` and a node `xy=t^e`, the exponent is the length of the actual
cotangent cokernel. The existing local algebra proves it is thickness times
residue degree. The associated fractional lattice is `P⁻length`, with zero
log metric of its generic section. Its arithmetic degree is proved to be
`length * log #(O_K/P)`. Finite tensor products sum these degrees.

This constructs the local-model correction; gluing the node charts into the
cotangent complex of a given arithmetic surface and the global Mumford
isomorphism remain separate geometric obligations.
-/

set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open NumberField ArithCoh.Parshin ArithCoh.Mumford
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- `O(nP)` with its actual inverse-ideal lattice and generic section of norm one. -/
def primeCorrection (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (n : ℕ) :
    MetrizedFractionalLine K where
  lattice := ((P : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ^ n
  lattice_ne_zero := pow_ne_zero _ (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hP))
  logMetric _ := 0

theorem primeCorrection_degree (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) (n : ℕ) :
    (primeCorrection P hP n).degree = (n : ℝ) * Real.log (Nat.card (𝓞 K ⧸ P)) := by
  unfold MetrizedFractionalLine.degree primeCorrection
  rw [map_pow, map_inv₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_pow,
    Rat.cast_inv, Rat.cast_natCast, Real.log_pow, Real.log_inv]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, mul_neg, neg_neg]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Node

variable (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥)
  {S : Type} [CommRing S] [Algebra (𝓞 K) S]
  (t : S) (ht : ∀ s : S, t * s = 0 → s = 0) (e : ℕ)
  [Module (𝓞 K ⧸ P) (S ⧸ Ideal.span {t})]
  [IsScalarTower (𝓞 K) (𝓞 K ⧸ P) (S ⧸ Ideal.span {t})]
  [Module.Finite (𝓞 K ⧸ P) (S ⧸ Ideal.span {t})]

/-- The node coefficient is computed from the actual cotangent cokernel. -/
def cotangentCorrection : MetrizedFractionalLine K :=
  primeCorrection P hP
    (Module.length (𝓞 K)
      (NodeOmega S (t ^ e) ⧸ LinearMap.range (nodeCanonicalMap S (t ^ e)))).toNat

include ht in
/-- Thickness and residue degree are proved coefficients, not assigned lengths. -/
theorem cotangentCorrection_eq :
    cotangentCorrection P hP t e =
      primeCorrection P hP (e * Module.finrank (𝓞 K ⧸ P) (S ⧸ Ideal.span {t})) := by
  unfold cotangentCorrection
  rw [nodeDefect_length_thickness (𝓞 K) P t ht e]
  simp

include ht in
theorem cotangentCorrection_degree :
    (cotangentCorrection P hP t e).degree =
      (e * Module.finrank (𝓞 K ⧸ P) (S ⧸ Ideal.span {t}) : ℕ) *
        Real.log (Nat.card (𝓞 K ⧸ P)) := by
  rw [cotangentCorrection_eq P hP t ht e, primeCorrection_degree]

end Node

section Family

variable {Z : Type*} [Fintype Z] (P : Z → Ideal (𝓞 K))
  [∀ z, (P z).IsMaximal] (hP : ∀ z, P z ≠ ⊥)
  (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
  (t : ∀ z, S z) (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0) (e : Z → ℕ)
  [∀ z, Module (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
  [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
  [∀ z, Module.Finite (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]

/-- A finite collection of actual node-cotangent corrections, with product lattice. -/
def boundaryCorrection : MetrizedFractionalLine K :=
  MetrizedFractionalLine.finiteTensor (fun z => cotangentCorrection (P z) (hP z) (t z) (e z))

include ht in
/-- The finite-place Noether term follows from local algebra and actual ideal norms. -/
theorem boundaryCorrection_degree :
    (boundaryCorrection P hP S t e).degree =
      ∑ z, (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
        Real.log (Nat.card (𝓞 K ⧸ P z)) := by
  rw [boundaryCorrection, MetrizedFractionalLine.finiteTensor_degree]
  exact Finset.sum_congr rfl fun z _ => cotangentCorrection_degree (P z) (hP z) (t z) (ht z) (e z)

end Family

end ArithCoh.DRR.Noether
