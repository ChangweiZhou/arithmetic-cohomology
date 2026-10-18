import ActualLocalPrincipalSpan
import ActualGaloisMuFrobenioid

/-!
# Realification commutes with the CORRECT fixed-stage mu quotient

The rational functions at H are first the actual fixed PREQUOTIENT field
units, then quotiented by their OWN full torsion. Their actual principal
divisor descends. The canonical source realification is unchanged by this
unit quotient: the two actual functors form a checked commuting triangle.
The actual p class still has divisor one at every H, hence spans R.

No equality between quotient invariants and invariant quotients is used.
No q-pilot containment or synchronized global cQ3 argument is asserted.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalMuRealification

open CategoryTheory Iut.Frobenioid
open Iut.SourceFaithful.ActualLocalRealification
open Iut.SourceFaithful.ActualLocalPrincipalSpan
open Iut.SourceFaithful.ActualGaloisMuFrobenioid

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (Γ : AddSubgroup ℝ)

/-- Source realification of the actual objectwise-mu local Frobenioid. -/
abbrev muRealify : ActualFrobMu p K Γ ⥤ Realified p K :=
  realify Γ (actualBMu p K Γ)
    (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ)

/-- The canonical arithmetic realification factors through the OWN-stage
mu quotient on the SAME actual Galois base. -/
theorem realify_after_mu :
    actualQuotientFunctor p K Γ ⋙ muRealify p K Γ = actualRealify p K Γ := by
  rfl

/-- Actual principal divisors of the correctly quotiented fixed-stage
rational functions. -/
def muPrincipalSpan (A : Base p K) : Submodule ℝ ℝ :=
  Submodule.span ℝ (Set.range (fun u : (actualBMu p K Γ).obj A =>
    (((divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).app A u : Γ) : ℝ)))

variable (hΓ : (1 : ℝ) ∈ Γ)

/-- The actual p class in the quotient of the fixed PREQUOTIENT group. -/
def muPrimeRational (A : Base p K) : (actualBMu p K Γ).obj A :=
  muMap (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) Γ) A (primeRational p K Γ hΓ A)

@[simp] theorem muPrimeRational_divisor (A : Base p K) :
    (((divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).app A (muPrimeRational p K Γ hΓ A) : Γ) : ℝ) = 1 :=
  primeRational_divisor p K Γ hΓ A

/-- The actual prime class survives the mu quotient, as its divisor is one. -/
theorem muPrimeRational_ne_zero (A : Base p K) : muPrimeRational p K Γ hΓ A ≠ 0 := by
  intro h
  have h1 := muPrimeRational_divisor p K Γ hΓ A
  rw [h, map_zero, AddSubgroup.coe_zero] at h1
  exact zero_ne_one h1

include hΓ in
/-- Thus the source realified rational-function monoid is R at every stage
also AFTER the actual fixed-stage mu quotient. -/
theorem muPrincipalSpan_eq_top (A : Base p K) : muPrincipalSpan p K Γ A = ⊤ := by
  apply top_unique
  intro x _
  have h1 : (1 : ℝ) ∈ muPrincipalSpan p K Γ A :=
    Submodule.subset_span ⟨muPrimeRational p K Γ hΓ A,
      muPrimeRational_divisor p K Γ hΓ A⟩
  have hx := (muPrincipalSpan p K Γ A).smul_mem x h1
  simpa only [smul_eq_mul, mul_one] using hx

end Iut.SourceFaithful.ActualLocalMuRealification
