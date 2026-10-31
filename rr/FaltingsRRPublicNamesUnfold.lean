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

/-! ## Appended for roadmap M15 (lane H, rr/FaltingsHodgeFibre*.lean)

Public names for three private carriers used by the Theorem 4(a)/(b) fibre algebra:
* `RR.primeGenericDegree` (the private `actualRRPrimeGenericDegree`, the `deg` of the d1
  interface) and its vanishing on vertical primes;
* `RR.divisorSheaf_locallyRankOne`;
* `RR.distinctPrimeFiniteIntersection_eq_zero_of_disjoint`: the actual finite Cartier
  intersection of two distinct primes vanishes when their closures are disjoint
  (its support lies in both closures, `RR.distinctPrimeMeeting_support_mem`).
-/
local macro "unfoldHodgeEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unfoldHodgeMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Every point of the actual finite meeting support of two distinct primes lies in both
prime closures. -/
theorem distinctPrimeMeeting_support_mem
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : RR.Prime C) (hpq : p ≠ q) (x : C.X)
    (hx : x ∈ (unfoldHodgeMeeting% actualRRDistinctPrimeMeeting_support) C hdim p q hpq) :
    x ∈ closure ({p.1} : Set C.X) ∧ x ∈ closure ({q.1} : Set C.X) := by
  have hx' : x ∈ ((unfoldHodgeMeeting% actualRRDistinctPrimeMeeting_support)
      C hdim p q hpq : Set C.X) := hx
  rw [(unfoldHodgeMeeting% actualRRDistinctPrimeMeeting_support_coe) C hdim p q hpq] at hx'
  obtain ⟨z, rfl⟩ := hx'
  have hcond := CategoryTheory.Limits.pullback.condition
    (f := (unfoldHodgeMeeting% actualRRPrimeImmersion) C p)
    (g := (unfoldHodgeMeeting% actualRRPrimeImmersion) C q)
  constructor
  · rw [← (unfoldHodgeMeeting% actualRRPrimeImmersion_range) C p]
    exact ⟨_, rfl⟩
  · rw [← (unfoldHodgeMeeting% actualRRPrimeImmersion_range) C q]
    exact ⟨_, (congrArg (fun f => f z) hcond).symm⟩

/-- The actual finite Cartier intersection of two distinct primes with disjoint closures
is zero. -/
theorem distinctPrimeFiniteIntersection_eq_zero_of_disjoint
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : RR.Prime C) (hpq : p ≠ q)
    (hdisj : Disjoint (closure ({p.1} : Set C.X)) (closure ({q.1} : Set C.X))) :
    RiemannRochConstruction.actualRRDistinctPrimeFiniteIntersection C hdim p q hpq = 0 := by
  unfold RiemannRochConstruction.actualRRDistinctPrimeFiniteIntersection
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨h1, h2⟩ := distinctPrimeMeeting_support_mem C hdim p q hpq x hx
  exact absurd h2 (Set.disjoint_left.mp hdisj h1)

section Hodge
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The generic degree of a prime (the `deg` of the d1 interface): the private
`actualRRPrimeGenericDegree`. -/
abbrev primeGenericDegree (p : RR.Prime C) : ℝ :=
  (unfoldHodgeEuler% actualRRPrimeGenericDegree) C hregular hdim p

theorem primeGenericDegree_vertical (p : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    primeGenericDegree C hregular hdim p = 0 :=
  (unfoldHodgeEuler% actualRRPrimeGenericDegree_vertical) C hregular hdim p hp

/-- `O(D)` is locally of rank one. -/
theorem divisorSheaf_locallyRankOne (D : RR.Divisor C) :
    LocallyRankOne (RR.divisorSheaf C hregular hdim D) :=
  (unfoldSignedLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D

end Hodge
end ArithCoh.Faltings.RR

/-! ## Appended for roadmap M13 (lane K, rr/FaltingsCanonicalDifferent*.lean and
rr/FaltingsCanonicalSectionAdjunction*.lean)

Public names for the horizontal Cartier divisor of a horizontal prime (the private
`actualRRHorizontalCartier`, the `E` of `actualRRHorizontalConstant`) and for the
integrality of its support (the private `actualRRPrimeClosure_isIntegral`). -/
local macro "unfoldDifferentLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The horizontal Cartier divisor of a horizontal prime `p` (the private
`actualRRHorizontalCartier`). -/
abbrev horizontalCartier (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f :=
  (unfoldDifferentLines% actualRRHorizontalCartier) C hregular hdim p hp

/-- Its support is integral (the private `actualRRPrimeClosure_isIntegral`). -/
theorem horizontalCartier_isIntegral (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    IsIntegral (horizontalCartier C hregular hdim p hp).D :=
  (unfoldDifferentLines% actualRRPrimeClosure_isIntegral) C p

end ArithCoh.Faltings.RR

/-! ## Appended for roadmap M5b (lane Λ, rr/FaltingsArakelovPrincipal*.lean)

Public form of the private native Euler readback `actualRRNativeEuler_divisor_finiteSum`
(module `FaltingsActualNativeSignedEuler`): the generic Euler characteristic of `O(D)` is that
of `O_X` plus the generic degree `Σ_p D_p · deg p` (`RR.primeGenericDegree`). It is used to
prove that a principal divisor has generic degree `0`. -/
local macro "unfoldPrincipalEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `χ_K(O(D)) = χ_K(O_X) + Σ_p D_p · deg p` (generic `H⁰ − H¹` ranks). -/
theorem divisorSheaf_nativeEuler (D : RR.Divisor C) :
    ((RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim D) 0 : ℝ) -
        RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim D) 1) =
      ((RiemannRochConstruction.originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 0 : ℝ) -
        RiemannRochConstruction.originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 1) +
      ∑ p ∈ D.1.support, (D.1 p : ℝ) * primeGenericDegree C hregular hdim p :=
  (unfoldPrincipalEuler% actualRRNativeEuler_divisor_finiteSum) C hregular hdim D

end ArithCoh.Faltings.RR

/-! ## Appended for roadmap M5b, part (a) (point count)

`RR.primeGenericDegree_eq_unitRank`: for a horizontal prime, the generic degree is the rank of
the original unit `H⁰(E, O_E)` determinant datum of its horizontal Cartier divisor (the private
`actualRRPrimeGenericDegree_eq_original_unitRank`). -/
local macro "unfoldPrincipalDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

theorem primeGenericDegree_eq_unitRank (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    letI : IsIntegral (horizontalCartier C hregular hdim p hp).D :=
      horizontalCartier_isIntegral C hregular hdim p hp
    primeGenericDegree C hregular hdim p =
      ((RiemannRochConstruction.originalSupportedUnitDetData C
        (horizontalCartier C hregular hdim p hp)).rank : ℝ) :=
  (unfoldPrincipalDegree% actualRRPrimeGenericDegree_eq_original_unitRank) C hregular hdim p hp

end ArithCoh.Faltings.RR
