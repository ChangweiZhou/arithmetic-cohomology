import ActualNativeLocalization
import ActualLocalMuRealification
import SourceFrobenioidFormalQuotient

/-!
# An actual nonarchimedean cQ3 local-global collection

For a genuine number-field extension L/F and chosen places z(w) over EVERY
finite place w of F, use the actual p-adic Galois Frobenioids attached to
the embedded completions L_z. The input B_w consists of actual local
Frobenioid determinant objects at the top orbit. Quotient their OWN fixed
prequotient rational functions by torsion, retain the whole Aut(B_w)
structure orbit, and glue using the DERIVED native localization scale.

Finite support of the actual divisor coordinates supplies a genuine global
arithmetic divisor with coefficient B_w.alpha/nativeScale(w). Its archimedean
coordinates are zero. Every localization isomorphism is constructed by exact
equality of realified objects, not postulated as an extra compatibility field.

Scope: this is a genuine nonarchimedean gluing constructor on actual
arithmetic categories. Source weights/common M, tensor roots, archimedean
members and identification with the original marked Theta output must still
supply their prescribed B_w. No q/Theta comparison is assumed here.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualNonarchGlobalCollection

open CategoryTheory NumberField Iut.Frobenioid
open Iut.LocalConstruct
open Iut.SourceFaithful.ActualLocalFieldRealization
open Iut.SourceFaithful.ActualLocalRealification
open Iut.SourceFaithful.ActualLocalMuRealification
open Iut.SourceFaithful.ActualGaloisMuFrobenioid
open Iut.SourceFaithful.ActualNativeLocalization
open Iut.SourceFaithful.SourceFrobenioidStructurePoly
open Iut.SourceFaithful.SourceFrobenioidFormalQuotient

universe u v

variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]

/-- The actual rational prime below w. -/
def placePrime (w : FinitePlace F) : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩

variable (chosen : FinitePlace F → FinitePlace L)
variable [chosenOver : ∀ w, Fact (FinitePlace.LiesOver (chosen w) w)]

local instance basePrime (w : FinitePlace F) : Fact (residueChar w = placePrime w) := ⟨rfl⟩
local instance upstairsPrime (w : FinitePlace F) :
    Fact (residueChar (chosen w) = placePrime w) :=
  ⟨Iut.residueChar_eq_of_liesOver (chosenOver w).out⟩

def localField (w : FinitePlace F) := completionImage (placePrime w) (chosen w)

abbrev LocalOrdinary (w : FinitePlace F) := PAdicGalois.FrobPf (placePrime w) (localField chosen w)
abbrev LocalMu (w : FinitePlace F) := ActualFrobMu (placePrime w) (localField chosen w) PAdicGalois.gammaQ

/-- The SAME actual determinant object after the correct own-stage mu quotient. -/
def muObject (B : ∀ w, LocalOrdinary chosen w) (w : FinitePlace F) : LocalMu chosen w :=
  (actualQuotientFunctor (placePrime w) (localField chosen w) PAdicGalois.gammaQ).obj (B w)

abbrev presentation (w : FinitePlace F) := Model.toElem
  (constPhi (OrbitObj (PAdicGalois.GK (placePrime w) (localField chosen w))) PAdicGalois.gammaQ)
  (actualBMu (placePrime w) (localField chosen w) PAdicGalois.gammaQ)
  (divGalMu (PAdicGalois.GK (placePrime w) (localField chosen w)) (PAdicGalois.ord (placePrime w))
    (PAdicGalois.ord_smul (placePrime w) (localField chosen w)) PAdicGalois.gammaQ)

abbrev realification (w : FinitePlace F) :=
  muRealify (placePrime w) (localField chosen w) PAdicGalois.gammaQ

abbrev localization (w : FinitePlace F) := nativeLocalize (placePrime w) w (chosen w)

def scale (w : FinitePlace F) : ℝ := nativeScale w (chosen w)

theorem scale_pos (w : FinitePlace F) : 0 < scale chosen w :=
  nativeScale_pos (placePrime w) w (chosen w)

variable (B : ∀ w, LocalOrdinary chosen w)

/-- This is the divisor of the actual local object, retained by the mu quotient. -/
def divisorCoordinate (w : FinitePlace F) : ℝ := ((muObject chosen B w).α : ℝ)

theorem global_support_finite
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) :
    (Function.support (fun w => divisorCoordinate chosen B w / scale chosen w)).Finite := by
  apply hB.subset
  intro w hw
  simp only [Function.mem_support] at hw ⊢
  intro hz
  exact hw (by rw [hz, zero_div])

/-- One actual global arithmetic object gluing the prescribed finite-place
determinants. Zero archimedean coordinates specify this restricted constructor. -/
def globalObject (hB : (Function.support (divisorCoordinate chosen B)).Finite) : GlobalRealified F :=
  ⟨pt, (Finsupp.ofSupportFinite
    (fun w => divisorCoordinate chosen B w / scale chosen w)
    (global_support_finite chosen B hB), 0)⟩

@[simp] theorem globalObject_finite_coordinate
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (w : FinitePlace F) :
    (globalObject chosen B hB).α.1 w = divisorCoordinate chosen B w / scale chosen w := rfl

@[simp] theorem globalObject_arch_coordinate
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (v : InfinitePlace F) :
    (globalObject chosen B hB).α.2 v = 0 := rfl

/-- The native localization factor cancels by its PROVED positivity. -/
theorem localized_divisor
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (w : FinitePlace F) :
    ((((localization chosen w).obj (globalObject chosen B hB)).α) : ℝ) =
      divisorCoordinate chosen B w := by
  change scale chosen w * (globalObject chosen B hB).α.1 w = _
  rw [globalObject_finite_coordinate, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (scale_pos chosen w).ne']

variable (hTop : ∀ w, (B w).base = OrbitObj.top)
include hTop

/-- The actual local realified object EQUALS the localization of the
constructed global object; no localization isomorphism is a new assumption. -/
theorem localized_object_eq
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (w : FinitePlace F) :
    (realification chosen w).obj (muObject chosen B w) =
      (localization chosen w).obj (globalObject chosen B hB) := by
  have ha := (localized_divisor chosen B hB w).symm
  change (⟨(B w).base, toRealDivisor PAdicGalois.gammaQ (B w).α⟩ :
    Realified (placePrime w) (localField chosen w)) =
    ⟨OrbitObj.top, Iut.SourceFaithful.ActualGlobalLocalCoordinate.coordinate F w
      (scale chosen w) (globalObject chosen B hB).α⟩
  rw [hTop w]
  apply congrArg (fun a : (⊤ : AddSubgroup ℝ) =>
    (⟨OrbitObj.top, a⟩ : Realified (placePrime w) (localField chosen w)))
  exact Subtype.ext ha

/-- The actual nonarchimedean cQ3 collection, with source structure-poly
objects, one global arithmetic object and ALL proved localization isomorphisms. -/
def decoratedCollection
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) :
    DecoratedCollections (presentation chosen) (muObject chosen B)
      (realification chosen) (localization chosen) where
  localObj w := Object.target (presentation chosen w) (muObject chosen B w)
  globalObj := globalObject chosen B hB
  localization w := eqToIso (localized_object_eq chosen B hTop hB w)

@[simp] theorem decoratedCollection_local_object
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (w : FinitePlace F) :
    ((decoratedCollection chosen B hTop hB).localObj w).obj = muObject chosen B w := rfl

/-- The entire original Aut(B_w)-orbit is stored; it is not collapsed to a coefficient. -/
@[simp] theorem decoratedCollection_structure_orbit
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) (w : FinitePlace F) :
    ((decoratedCollection chosen B hTop hB).localObj w).structurePoly =
      targetOrbit (𝟙 (muObject chosen B w)) := rfl

@[simp] theorem decoratedCollection_global
    (hB : (Function.support (divisorCoordinate chosen B)).Finite) :
    (decoratedCollection chosen B hTop hB).globalObj = globalObject chosen B hB := rfl

end Iut.SourceFaithful.ActualNonarchGlobalCollection
