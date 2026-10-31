import FaltingsRRPublicNames

/-! # Public unfolding of `RR.divisorSheaf` (roadmap M2, Lane K bridge)

The single bridge file through which Lane K reaches the private carriers of
`FaltingsRRActualSignedDivisorLines`. Everything here is a public name for a private
declaration, or an unfolding equation proved by `rfl`:

* `RR.primeImmersion C p` (the reduced closure of `p`), closed, with range `closure {p}` and with
  affine ideals equal to the prime of `p` (`RR.primeImmersion_ker`);
* `RR.primeNegative C p = O(-p)` (its ideal sheaf), `RR.primePositive = O(p)` (the inverse
  cocycle line) with `RR.primeNegativePositiveIso : O(-p) ⊗ O(p) ≅ O`, both locally rank one;
* `RR.primePower`, `RR.integerPrimeSheaf`, `RR.finiteSheafList` with their defining equations,
  and `RR.divisorSheaf_eq : O(D) = finiteSheafList D.1 D.1.support.toList`.

The chart-module presentations with explicit cocycles are in `FaltingsCanonicalCartierDivisorChart`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

local macro "unfoldSignedLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The reduced closure of a prime divisor, as a scheme. -/
abbrev primeClosure (p : RR.Prime C) : Scheme := (unfoldSignedLines% actualRRPrimeClosure) C p

/-- Its closed immersion into the surface. -/
abbrev primeImmersion (p : RR.Prime C) : primeClosure C p ⟶ C.X :=
  (unfoldSignedLines% actualRRPrimeImmersion) C p

theorem primeImmersion_isClosedImmersion (p : RR.Prime C) :
    IsClosedImmersion (primeImmersion C p) :=
  (unfoldSignedLines% actualRRPrimeImmersion_isClosedImmersion) C p

theorem primeImmersion_range (p : RR.Prime C) :
    Set.range (primeImmersion C p) = closure ({p.1} : Set C.X) :=
  (unfoldSignedLines% actualRRPrimeImmersion_range) C p

/-- On an affine open containing `p`, the ideal of the closure of `p` is the prime of `p`. -/
theorem primeImmersion_ker (p : RR.Prime C) (U : C.X.Opens) (hU : IsAffineOpen U)
    (hpU : p.1 ∈ U) :
    RingHom.ker ((primeImmersion C p).app U).hom = (hU.primeIdealOf ⟨p.1, hpU⟩).asIdeal := by
  have h := (unfoldSignedLines% actualRRPrimeImmersion_kernel_idealOn) C p U hU hpU
  rwa [Scheme.Hom.ker_apply] at h

/-- `O(-p)`: the ideal sheaf of the closure of `p`. -/
abbrev primeNegative (p : RR.Prime C) : C.X.Modules := (unfoldSignedLines% actualRRPrimeNegative) C p

theorem primeNegative_eq (p : RR.Prime C) :
    primeNegative C p = immersionIdealSheaf (primeImmersion C p) := rfl

section Signed
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

include hregular hdim in
theorem primeNegative_locallyRankOne (p : RR.Prime C) : LocallyRankOne (primeNegative C p) :=
  (unfoldSignedLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p

/-- `O(p)`: the inverse cocycle line of `O(-p)`. -/
abbrev primePositive (p : RR.Prime C) : C.X.Modules :=
  (unfoldSignedLines% actualRRPrimePositive) C hregular hdim p

theorem primePositive_locallyRankOne (p : RR.Prime C) :
    LocallyRankOne (primePositive C hregular hdim p) :=
  (unfoldSignedLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

/-- `O(-p) ⊗ O(p) ≅ O`. -/
def primeNegativePositiveIso (p : RR.Prime C) :
    sheafTensor (primeNegative C p) (primePositive C hregular hdim p) ≅
      SheafOfModules.unit C.X.ringCatSheaf :=
  (unfoldSignedLines% actualRRPrimeNegativePositiveIso) C hregular hdim p

/-- Signed tensor powers of `O(±p)`. -/
abbrev primePower (p : RR.Prime C) (positive : Bool) (n : ℕ) : C.X.Modules :=
  (unfoldSignedLines% actualRRPrimePower) C hregular hdim p positive n

theorem primePower_zero (p : RR.Prime C) (positive : Bool) :
    primePower C hregular hdim p positive 0 = SheafOfModules.unit C.X.ringCatSheaf := rfl

theorem primePower_succ (p : RR.Prime C) (positive : Bool) (n : ℕ) :
    primePower C hregular hdim p positive (n + 1) =
      sheafTensor (if positive then primePositive C hregular hdim p else primeNegative C p)
        (primePower C hregular hdim p positive n) := rfl

/-- `O(n·p)` for an integer `n`. -/
abbrev integerPrimeSheaf (p : RR.Prime C) (z : ℤ) : C.X.Modules :=
  (unfoldSignedLines% actualRRIntegerPrimeSheaf) C hregular hdim p z

theorem integerPrimeSheaf_ofNat (p : RR.Prime C) (n : ℕ) :
    integerPrimeSheaf C hregular hdim p (Int.ofNat n) = primePower C hregular hdim p true n := rfl

theorem integerPrimeSheaf_negSucc (p : RR.Prime C) (n : ℕ) :
    integerPrimeSheaf C hregular hdim p (Int.negSucc n) =
      primePower C hregular hdim p false (n + 1) := rfl

/-- The tensor product of the factors `O(d_p·p)` along a list of primes. -/
abbrev finiteSheafList (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C)) : C.X.Modules :=
  (unfoldSignedLines% actualRRFiniteSheafList) C hregular hdim d ps

theorem finiteSheafList_nil (d : RR.Prime C →₀ ℤ) :
    finiteSheafList C hregular hdim d [] = SheafOfModules.unit C.X.ringCatSheaf := rfl

theorem finiteSheafList_cons (d : RR.Prime C →₀ ℤ) (p : RR.Prime C) (ps : List (RR.Prime C)) :
    finiteSheafList C hregular hdim d (p :: ps) =
      sheafTensor (integerPrimeSheaf C hregular hdim p (d p))
        (finiteSheafList C hregular hdim d ps) := rfl

/-- **Unfolding of `O(D)`.** -/
theorem divisorSheaf_eq (D : RR.Divisor C) :
    RR.divisorSheaf C hregular hdim D = finiteSheafList C hregular hdim D.1 D.1.support.toList :=
  rfl

end Signed

end ArithCoh.Faltings.RR
