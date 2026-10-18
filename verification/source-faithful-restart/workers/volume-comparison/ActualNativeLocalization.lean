import ActualGlobalLocalCoordinate
import ActualLocalPrincipalSpan
import ActualCompletionTower
import Iut.Concrete.LocalConstruct.Arithmetic

/-!
# Native normalization of the genuine global-to-local localization

IUT I Example3.5(i), p84, prescribes
  log_mod(p) |-> (1/[L_z:F_w]) log_Phi(p).

The actual global arithmetic-divisor coordinate is discrete ord_w, so
ord_w(p)=e_w. The actual local spectral p-adic order satisfies ord(p)=1.
Consequently the coordinate factor is DERIVED as 1/(d*e_w), where d is
the degree of the genuine extension of completions F_w -> L_z. It is
positive, satisfies the native generator assignment, and is the unique
coordinate factor satisfying that assignment.

This file uses actual principal divisors, actual completions and their
embeddings into PadicAlgCl. It neither chooses a q-volume nor assumes a
comparison equivalent to Corollary3.12. The marked global collection is a
separate application of this localization.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualNativeLocalization

open CategoryTheory NumberField Iut.Frobenioid Iut.Arakelov
open Iut.LocalConstruct
open Iut.SourceFaithful.ActualGlobalLocalCoordinate
open Iut.SourceFaithful.ActualLocalRealification
open Iut.SourceFaithful.ActualLocalPrincipalSpan
open Iut.SourceFaithful.ActualLocalFieldRealization
open Iut.SourceFaithful.ActualCompletionTower

universe u v

section PrimeDivisor

variable {F : Type u} [Field F] [NumberField F] (w : FinitePlace F)

/-- The actual residue characteristic is nonzero in the number field. -/
theorem residueChar_ne_zero : (residueChar w : F) ≠ 0 := by
  exact_mod_cast (residueChar_prime w).ne_zero

/-- The local discrete coordinate of the ACTUAL principal residue-prime
divisor is its genuine ramification index. -/
theorem principal_residueChar_ord :
    (ArithLineBundle.principal (residueChar w : F) (residueChar_ne_zero w)).ord w =
      (ramIdx F w : ℤ) := by
  unfold ArithLineBundle.ord
  change -WithZero.log (Valued.v
    (algebraMap F (completionAt F w) (residueChar w : F))) = _
  rw [valued_residueChar, WithZero.log_exp, neg_neg]

theorem principal_residueChar_coordinate :
    (divOf F ⟨(residueChar w : F), residueChar_ne_zero w⟩).1 w = (ramIdx F w : ℝ) := by
  rw [divOf, ArithLineBundle'.toDiv_fst_apply, principal_residueChar_ord]
  norm_cast

/-- The p-generator supported at the specified place, in the actual global
arithmetic-divisor space. This is its local component, not the whole principal divisor. -/
def pDivisor : ArithDiv F := by
  classical
  exact (Finsupp.single w (ramIdx F w : ℝ), 0)

@[simp] theorem pDivisor_coordinate : (pDivisor w).1 w = (ramIdx F w : ℝ) := by
  classical
  simp only [pDivisor, Finsupp.single_eq_same]

/-- Its coefficient is PROVED equal to the coefficient of the actual
principal residue characteristic. -/
theorem pDivisor_principal_coordinate :
    (pDivisor w).1 w = (divOf F ⟨(residueChar w : F), residueChar_ne_zero w⟩).1 w := by
  rw [pDivisor_coordinate, principal_residueChar_coordinate]

def pDivisorObject : GlobalRealified F := ⟨pt, pDivisor w⟩

end PrimeDivisor

section Tower

variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]
variable (prime : Nat.Primes) (w : FinitePlace F) (z : FinitePlace L)
variable [hw : Fact (residueChar w = prime)] [hz : Fact (residueChar z = prime)]
variable [hzw : Fact (FinitePlace.LiesOver z w)]

/-- The native coefficient is determined by the ACTUAL local degree and
ramification. There is no free numerical normalization parameter. -/
def nativeScale : ℝ :=
  1 / ((localDegree w z : ℝ) * (ramIdx F w : ℝ))

include prime hw hz hzw

theorem nativeScale_pos : 0 < nativeScale w z := by
  apply one_div_pos.mpr
  exact mul_pos (by exact_mod_cast localDegree_pos prime w z)
    (by exact_mod_cast ramIdx_pos w)

/-- Native source generator assignment, including the ramification conversion. -/
theorem nativeScale_generator :
    nativeScale w z * (ramIdx F w : ℝ) = 1 / (localDegree w z : ℝ) := by
  have hd : (localDegree w z : ℝ) ≠ 0 :=
    (show (0 : ℝ) < localDegree w z by exact_mod_cast localDegree_pos prime w z).ne'
  have he : (ramIdx F w : ℝ) ≠ 0 :=
    (show (0 : ℝ) < ramIdx F w by exact_mod_cast ramIdx_pos w).ne'
  unfold nativeScale
  field_simp [hd, he] <;> ring

/-- The source assignment determines the coordinate scale uniquely. -/
theorem nativeScale_unique (c : ℝ)
    (hc : c * (ramIdx F w : ℝ) = 1 / (localDegree w z : ℝ)) :
    c = nativeScale w z := by
  have he : (ramIdx F w : ℝ) ≠ 0 :=
    (show (0 : ℝ) < ramIdx F w by exact_mod_cast ramIdx_pos w).ne'
  apply mul_right_cancel₀ he
  exact hc.trans (nativeScale_generator prime w z).symm

/-- The genuine global-to-local functor with DERIVED native normalization,
landing in the local field realized by the actual selected completion. -/
def nativeLocalize : GlobalRealified F ⥤ Realified prime (completionImage prime z) :=
  coordinateFunctor F prime (completionImage prime z) w (nativeScale w z)
    (nativeScale_pos prime w z)

theorem nativeLocalize_pDivisor :
    ((((nativeLocalize prime w z).obj (pDivisorObject w)).α) : ℝ) =
      1 / (localDegree w z : ℝ) := by
  change nativeScale w z * (pDivisor w).1 w = _
  rw [pDivisor_coordinate, nativeScale_generator prime w z]

/-- The same assignment is checked on the ACTUAL principal divisor. -/
theorem nativeLocalize_principal_residueChar :
    ((((nativeLocalize prime w z).obj
      (⟨pt, divOf F ⟨(residueChar w : F), residueChar_ne_zero w⟩⟩ : GlobalRealified F)).α) : ℝ) =
      1 / (localDegree w z : ℝ) := by
  change nativeScale w z *
    (divOf F ⟨(residueChar w : F), residueChar_ne_zero w⟩).1 w = _
  rw [principal_residueChar_coordinate, nativeScale_generator prime w z]

/-- Source-exact expression with the ACTUAL local log_Phi(p), whose value1
was proved from its spectral norm, rather than assigned by a new hypothesis. -/
theorem nativeLocalize_source_assignment :
    ((((nativeLocalize prime w z).obj (pDivisorObject w)).α) : ℝ) =
      (1 / (localDegree w z : ℝ)) *
        PAdicGalois.ord prime (primeElement prime) := by
  rw [primeElement_ord, mul_one]
  exact nativeLocalize_pDivisor prime w z

end Tower

end Iut.SourceFaithful.ActualNativeLocalization
