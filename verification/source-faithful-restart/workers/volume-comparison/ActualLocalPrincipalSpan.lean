import ActualLocalRealification
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The actual local principal-divisor span is R at every Galois stage

FrdI Proposition5.3 defines realified rational functions as the REAL SPAN
of the original principal-divisor image. We prove that this span really is
R for the actual p-adic Galois Frobenioid, using the actual p in every fixed
prequotient field. This supplies the arithmetic identification used by
ActualLocalRealification; it is not a numerical q-pilot calibration.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualLocalPrincipalSpan

open CategoryTheory Iut.Frobenioid Iut.SourceFaithful.ActualLocalRealification

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The actual rational prime as a unit in the algebraic closure. -/
def primeElement : PAdicGalois.Mul p :=
  Additive.ofMul (Units.mk0 (p : PadicAlgCl p)
    (by exact_mod_cast hp.out.ne_zero))

/-- This actual prime, rather than an arbitrary chosen nonzero value,
has the source-normalized p-adic order one. -/
theorem primeElement_ord : PAdicGalois.ord p (primeElement p) = 1 := by
  change -Real.logb p ‖(p : PadicAlgCl p)‖ = 1
  have hcast : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) :=
    (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p).symm
  rw [hcast, PadicAlgCl.norm_extends, Padic.norm_p, Real.logb_inv,
    Real.logb_self_eq_one (by exact_mod_cast hp.out.one_lt), neg_neg]

/-- Every actual K-automorphism fixes the rational prime. -/
theorem primeElement_fixed (σ : PAdicGalois.GK p K) :
    σ • primeElement p = primeElement p := by
  apply congrArg Additive.ofMul
  apply Units.ext
  change σ (p : PadicAlgCl p) = p
  exact map_natCast σ p

variable (Γ : AddSubgroup ℝ) (hΓ : (1 : ℝ) ∈ Γ)

/-- At EVERY open-subgroup stage, the actual p belongs to the fixed
prequotient rational-function group. -/
def primeRational (A : Base p K) :
    (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).obj A :=
  ⟨primeElement p, by
    refine ⟨?_, fun σ _ => primeElement_fixed p K σ⟩
    change PAdicGalois.ord p (primeElement p) ∈ Γ
    rw [primeElement_ord]
    exact hΓ⟩

@[simp] theorem primeRational_divisor (A : Base p K) :
    (((divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).app A (primeRational p K Γ hΓ A) : Γ) : ℝ) = 1 :=
  primeElement_ord p

/-- The source's actual real span of principal divisors, without replacing
the rational-function group by an arbitrary real-valued coordinate. -/
def principalSpan (A : Base p K) : Submodule ℝ ℝ :=
  Submodule.span ℝ (Set.range (fun u :
    (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) Γ).obj A =>
        (((divGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
          (PAdicGalois.ord_smul p K) Γ).app A u : Γ) : ℝ)))

include hΓ in
/-- Hence the real rational-function monoid in FrdI Proposition5.3 is
exactly R at every actual Galois stage. -/
theorem principalSpan_eq_top (A : Base p K) : principalSpan p K Γ A = ⊤ := by
  apply top_unique
  intro x _
  have h1 : (1 : ℝ) ∈ principalSpan p K Γ A :=
    Submodule.subset_span ⟨primeRational p K Γ hΓ A, primeRational_divisor p K Γ hΓ A⟩
  have hx := (principalSpan p K Γ A).smul_mem x h1
  simpa only [smul_eq_mul, mul_one] using hx

theorem gammaZ_one : (1 : ℝ) ∈ PAdicGalois.gammaZ := by
  exact ⟨1, by simp⟩

theorem gammaQ_one : (1 : ℝ) ∈ PAdicGalois.gammaQ := by
  refine ⟨1, ?_⟩
  norm_num

end Iut.SourceFaithful.ActualLocalPrincipalSpan
