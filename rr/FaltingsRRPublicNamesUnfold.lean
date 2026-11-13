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

/-! ## Appended for roadmap M5(g) (arch lane, rr/FaltingsRRPartitionIndependenceFull.lean)

Public names for the private point-fibre Green datum of `FaltingsRRActualFiniteSignedPointGreenNorm`
and for the pieces through which the frame partition `P` enters it:
* `RR.horizontalGreenData` (the chosen Green frame/pole datum, a `Classical.choice` over
  `RR.horizontalGreenDataType`, whose only `P`-dependence is the Cartier Green norm coefficient),
  its coordinates and coefficient;
* `RR.horizontalSupportCoordinates` (the selected support chart) with its rfl factorization
  `RR.horizontalSupportCoordinates_eq` through `RR.horizontalSupportCoordinatesOf`, which only
  sees the chart section `(RR.horizontalGreenData …).1` and a family of chart coordinates;
* the datum carriers (`RR.PointGreenDatum` …) and the defining equations of the private
  definitions (their `eq_n` lemmas, republished verbatim).
-/
local macro "pimPriv%" m:ident n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore m.getId
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pimEq%" m:ident n:ident : term => do
  let i := Lean.mkIdent (Lean.mkPrivateNameCore m.getId
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
  `(@$i)

namespace ArithCoh.Faltings.RR
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct Classical

section PartitionGreenDatum
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance pimPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance pimSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The carrier of the private point-fibre Green datum. -/
abbrev PointGreenDatum (M : C.X.Modules) (q : ComplexRationalPoint C σ) : Type :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm ActualRRPointGreenDatum) C σ M q

abbrev PointGreenDatum.coordinate {M : C.X.Modules} {q : ComplexRationalPoint C σ}
    (d : PointGreenDatum C σ M q) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj M) q.val ≃ₗ[ℂ]
      ℂ :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm ActualRRPointGreenDatum.coordinate) d

abbrev PointGreenDatum.coefficient {M : C.X.Modules} {q : ComplexRationalPoint C σ}
    (d : PointGreenDatum C σ M q) : ℝ :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm ActualRRPointGreenDatum.coefficient) d

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The private finite-list point-fibre Green datum (its Hermitian core is the public
`actualRRFiniteSheafListPointCore`). -/
abbrev finiteSheafListPointGreenDatum (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C))
    (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (finiteSheafList C hregular hdim d ps) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRFiniteSheafListPointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected d ps q

abbrev integerPrimePointGreenDatum (p : RR.Prime C) (z : ℤ) (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (integerPrimeSheaf C hregular hdim p z) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRIntegerPrimePointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p z q

abbrev primePowerPointGreenDatum (p : RR.Prime C) (positive : Bool) (n : ℕ)
    (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (primePower C hregular hdim p positive n) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePowerPointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p positive n q

abbrev primeNegativePointGreenDatum (p : RR.Prime C) (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (primeNegative C p) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimeNegativePointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p q

abbrev primePositivePointGreenDatum (p : RR.Prime C) (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (primePositive C hregular hdim p) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePositivePointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p q

abbrev horizontalNegativePointGreenDatum (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (q : ComplexRationalPoint C σ) :
    PointGreenDatum C σ (primeNegative C p) q :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRHorizontalNegativePointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p hp q

/-! Defining equations of the private datum recursion, republished verbatim. -/
theorem finiteSheafListPointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRFiniteSheafListPointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRFiniteSheafListPointGreenDatum.eq_1
theorem finiteSheafListPointGreenDatum_eq_2 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRFiniteSheafListPointGreenDatum.eq_2) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRFiniteSheafListPointGreenDatum.eq_2
theorem integerPrimePointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRIntegerPrimePointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRIntegerPrimePointGreenDatum.eq_1
theorem integerPrimePointGreenDatum_eq_2 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRIntegerPrimePointGreenDatum.eq_2) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRIntegerPrimePointGreenDatum.eq_2
theorem primePowerPointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePowerPointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePowerPointGreenDatum.eq_1
theorem primePowerPointGreenDatum_eq_2 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePowerPointGreenDatum.eq_2) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePowerPointGreenDatum.eq_2
theorem primeNegativePointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimeNegativePointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimeNegativePointGreenDatum.eq_1
theorem primePositivePointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePositivePointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRPrimePositivePointGreenDatum.eq_1
theorem horizontalNegativePointGreenDatum_eq_1 : type_of%
    (pimEq% FaltingsRRActualFiniteSignedPointGreenNorm
      actualRRHorizontalNegativePointGreenDatum.eq_1) :=
  pimEq% FaltingsRRActualFiniteSignedPointGreenNorm actualRRHorizontalNegativePointGreenDatum.eq_1

/-! The horizontal pieces. -/
variable (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
local instance pimHorizontalIntegral : IsIntegral (horizontalCartier C hregular hdim p hp).D :=
  horizontalCartier_isIntegral C hregular hdim p hp
attribute [local instance] RiemannRochConstruction.coordinateAlgebra
local instance pimGenericField :
    Field (RiemannRochConstruction.primeHorizontalGenericField C
      (horizontalCartier C hregular hdim p hp)) :=
  RiemannRochConstruction.primeHorizontalGenericField_field C _
local instance pimGenericFinite :
    FiniteDimensional K (RiemannRochConstruction.primeHorizontalGenericField C
      (horizontalCartier C hregular hdim p hp)) :=
  RiemannRochConstruction.primeHorizontalGenericField_finite C _
local instance pimGenericSeparable :
    Algebra.IsSeparable K (RiemannRochConstruction.primeHorizontalGenericField C
      (horizontalCartier C hregular hdim p hp)) :=
  RiemannRochConstruction.primeHorizontalGenericField_separable C _

/-- Index type of the ordered complex support points of a horizontal prime. -/
abbrev HorizontalSupportIndex : Type :=
  Fin (RiemannRochConstruction.primeHorizontalOrderedPoints C
    (horizontalCartier C hregular hdim p hp) σ).length

/-- The `j`-th ordered complex support point. -/
abbrev horizontalOrderedPoint (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    ComplexRationalPoint C σ :=
  (pimPriv% FaltingsRRActualHorizontalPointGreenFrame actualRRHorizontalOrderedPoint)
    C hregular hdim p hp σ j

/-- The type of the chosen Green frame/pole datum at `j`, as a function of the Cartier Green
norm coefficient `c` (the only place where the partition enters it). -/
def horizontalGreenDataType (j : HorizontalSupportIndex C hregular hdim σ p hp)
    (c : ∀ (W : (complexFibre C σ).Opens),
      W ≤ (complexFibreChosenChart C σ hSmooth (horizontalOrderedPoint C hregular hdim σ p hp j)).affineOpen →
      ∀ (a : ComplexFibreChartSectionRing C σ hSmooth
        (horizontalOrderedPoint C hregular hdim σ p hp j)),
      W = (complexFibre C σ).basicOpen a → ComplexFibreAffinePoint C σ W →
      ComplexFibreOpenSectionRing C σ W → ℂ → ℝ) : Type :=
  Σ (a : ComplexFibreChartSectionRing C σ hSmooth (horizontalOrderedPoint C hregular hdim σ p hp j)),
    Σ (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
      { t : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a) //
        let W := (complexFibre C σ).basicOpen a
        let U : (complexFibre C σ).affineOpens :=
          ⟨W, (complexFibreChosenChart C σ hSmooth
            (horizontalOrderedPoint C hregular hdim σ p hp j)).isAffineOpen.basicOpen a⟩
        t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W) ∧
        (horizontalOrderedPoint C hregular hdim σ p hp j).val.ker.ideal U = Ideal.span {t} ∧
        Set.range (horizontalOrderedPoint C hregular hdim σ p hp j).val ⊆
          (W : Set (complexFibre C σ)) ∧
        0 < c W ((complexFibre C σ).basicOpen_le a) a rfl r t 0 }

/-- The private chosen Green frame/pole datum. -/
abbrev horizontalGreenData (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    horizontalGreenDataType C hregular hdim σ hSmooth p hp j
      (complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
        (horizontalOrderedPoint C hregular hdim σ p hp j)) :=
  (pimPriv% FaltingsRRActualHorizontalPointGreenNorm actualRRHorizontalPointOriginalGreenData)
    C hregular hdim p hp σ hSmooth P A hConnected j

abbrev horizontalGreenCoordinates (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    GeometricComplexPointFibre (horizontalOrderedPoint C hregular hdim σ p hp j).val.ker.toModules
      (horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ :=
  (pimPriv% FaltingsRRActualHorizontalPointGreenNorm actualRRHorizontalPointOriginalGreenCoordinates)
    C hregular hdim p hp σ hSmooth P A hConnected j

abbrev horizontalGreenCoefficient (j : HorizontalSupportIndex C hregular hdim σ p hp) : ℝ :=
  (pimPriv% FaltingsRRActualHorizontalPointGreenNorm actualRRHorizontalPointOriginalGreenCoefficient)
    C hregular hdim p hp σ hSmooth P A hConnected j

abbrev horizontalOtherGreenProduct (j : HorizontalSupportIndex C hregular hdim σ p hp) : ℝ :=
  (pimPriv% FaltingsRRActualHorizontalArithmeticGreenFibre
    actualRRHorizontalAffine_otherOriginalGreenProduct)
    C p hdim hp σ hregular hSmooth P A hConnected j

abbrev horizontalAllGreenProduct (q : ComplexRationalPoint C σ) : ℝ :=
  (pimPriv% FaltingsRRActualHorizontalArithmeticAwayGreen
    actualRRHorizontalAffine_allOriginalGreenProduct)
    C p hdim hp σ hregular hSmooth P A hConnected q

theorem horizontalOtherGreenProduct_eq (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    horizontalOtherGreenProduct C hregular hdim σ hSmooth P A hConnected p hp j =
      ∏ k : HorizontalSupportIndex C hregular hdim σ p hp,
        if horizontalOrderedPoint C hregular hdim σ p hp k =
            horizontalOrderedPoint C hregular hdim σ p hp j then 1
        else complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
          (horizontalOrderedPoint C hregular hdim σ p hp k)
          (horizontalOrderedPoint C hregular hdim σ p hp j) := rfl

theorem horizontalAllGreenProduct_eq (q : ComplexRationalPoint C σ) :
    horizontalAllGreenProduct C hregular hdim σ hSmooth P A hConnected p hp q =
      ∏ k : HorizontalSupportIndex C hregular hdim σ p hp,
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
          (horizontalOrderedPoint C hregular hdim σ p hp k) q := rfl

abbrev horizontalSupportPointGreenDatum (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    PointGreenDatum C σ (primeNegative C p) (horizontalOrderedPoint C hregular hdim σ p hp j) :=
  (pimPriv% FaltingsRRActualFiniteSignedPointGreenNorm actualRRHorizontalSupportPointGreenDatum)
    C hregular hdim σ hSmooth P A hConnected p hp j

abbrev horizontalSupportCoordinates (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (primeNegative C p)) (horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ :=
  (pimPriv% FaltingsRRActualHorizontalSelectedSupportCoordinate
    actualRRHorizontalOriginalPrimeSupportCoordinates)
    C hregular hdim p hp σ hSmooth P A hConnected j

theorem horizontalSupportPointGreenDatum_coordinate
    (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    (horizontalSupportPointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp j).coordinate =
      horizontalSupportCoordinates C hregular hdim σ hSmooth P A hConnected p hp j := rfl

theorem horizontalSupportPointGreenDatum_coefficient
    (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    (horizontalSupportPointGreenDatum C hregular hdim σ hSmooth P A hConnected p hp j).coefficient =
      horizontalGreenCoefficient C hregular hdim σ hSmooth P A hConnected p hp j *
        horizontalOtherGreenProduct C hregular hdim σ hSmooth P A hConnected p hp j := rfl

/-- The original arithmetic tensor chart of an affine open `U` (private
`actualRRHorizontalAffine_originalTensorChart`). -/
abbrev horizontalTensorChart (U : C.X.Opens) (hU : IsAffineOpen U) :
    letI : IsAffine U.toScheme := hU
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
      (U.ι ≫ C.f).sectionsAlgebra ⊤
    Spec (CommRingCat.of (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤)))) ⟶
      complexFibre C σ :=
  (pimPriv% FaltingsRRActualHorizontalTensorChart actualRRHorizontalAffine_originalTensorChart)
    C U hU σ

/-- Chart coordinate families over the support chart section `X`: the data the selected
support coordinate is read from, after the chart-availability choice. -/
def horizontalSupportChartFamily (j : HorizontalSupportIndex C hregular hdim σ p hp)
    (X : ComplexFibreChartSectionRing C σ hSmooth (horizontalOrderedPoint C hregular hdim σ p hp j)) :
    Type :=
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  ∀ (U : C.X.Opens) (hU : IsAffineOpen U)
    (_e : (immersionIdealSheaf (primeImmersion C p)).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf),
    letI : IsAffine U.toScheme := hU
    letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
      (U.ι ≫ C.f).sectionsAlgebra ⊤
    letI : IsOpenImmersion (horizontalTensorChart C σ U hU) :=
      (pimPriv% FaltingsRRActualHorizontalTensorChart
        actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
    ∀ (W : (Spec (CommRingCat.of
        (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).affineOpens),
      (∀ b : RiemannRochConstruction.primeHorizontalPointIndex K
          (RiemannRochConstruction.primeHorizontalGenericField C
            (horizontalCartier C hregular hdim p hp)),
        RiemannRochConstruction.primeHorizontalOriginalPoint C
            (horizontalCartier C hregular hdim p hp) σ b ≠
          horizontalOrderedPoint C hregular hdim σ p hp j →
          (RiemannRochConstruction.primeHorizontalOriginalPoint C
            (horizontalCartier C hregular hdim p hp) σ b).val default ∉
            ((show (complexFibre C σ).affineOpens from
              ⟨(horizontalTensorChart C σ U hU) ''ᵁ W.1,
                W.2.image_of_isOpenImmersion (horizontalTensorChart C σ U hU)⟩).1)) →
      (show (complexFibre C σ).affineOpens from
          ⟨(horizontalTensorChart C σ U hU) ''ᵁ W.1,
            W.2.image_of_isOpenImmersion (horizontalTensorChart C σ U hU)⟩).1 ≤
        (complexFibre C σ).basicOpen X →
      Set.range (horizontalOrderedPoint C hregular hdim σ p hp j).val ⊆
        (((show (complexFibre C σ).affineOpens from
          ⟨(horizontalTensorChart C σ U hU) ''ᵁ W.1,
            W.2.image_of_isOpenImmersion (horizontalTensorChart C σ U hU)⟩).1 :
              (complexFibre C σ).Opens) : Set (complexFibre C σ)) →
      GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        (primeNegative C p)) (horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ

/-- The selected support coordinate as a function of the chart section `X` and of the chart
coordinate family: the chart-availability choice depends on `X` only. -/
def horizontalSupportCoordinatesOf (j : HorizontalSupportIndex C hregular hdim σ p hp)
    (X : ComplexFibreChartSectionRing C σ hSmooth (horizontalOrderedPoint C hregular hdim σ p hp j))
    (hX : Set.range (horizontalOrderedPoint C hregular hdim σ p hp j).val ⊆
      ((complexFibre C σ).basicOpen X : Set (complexFibre C σ)))
    (F : horizontalSupportChartFamily C hregular hdim σ hSmooth p hp j X) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (primeNegative C p)) (horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  let UG : (complexFibre C σ).affineOpens :=
    ⟨(complexFibre C σ).basicOpen X, (complexFibreChosenChart C σ hSmooth
      (horizontalOrderedPoint C hregular hdim σ p hp j)).isAffineOpen.basicOpen X⟩
  have av := RiemannRochConstruction.actualRRHorizontal_originalChart_available
    C hregular hdim p hp σ (horizontalOrderedPoint C hregular hdim σ p hp j) UG.1 hX
  choose U hU e W hqW hWG hAway using av
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  exact F U hU e W hAway hWG hqW

/-- The chart coordinate family of the selected support coordinate at the partition `P`. -/
def horizontalSupportChartCoordinates (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    horizontalSupportChartFamily C hregular hdim σ hSmooth p hp j
      (horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).1 :=
  fun U hU e W hAway hWG hqW =>
    (pimPriv% FaltingsRRActualHorizontalSelectedSupportCoordinate
      actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart)
      C hregular hdim p hp σ hSmooth P A hConnected U hU e j W hAway hWG hqW

/-- The selected support coordinate at `P`, read through `horizontalSupportCoordinatesOf`. -/
def horizontalSupportCoordinatesAt (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      (primeNegative C p)) (horizontalOrderedPoint C hregular hdim σ p hp j).val ≃ₗ[ℂ] ℂ :=
  horizontalSupportCoordinatesOf C hregular hdim σ hSmooth p hp j
    (horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).1
    (horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.2.2.2.2.1
    (horizontalSupportChartCoordinates C hregular hdim σ hSmooth P A hConnected p hp j)

/-- **Factorization of the selected support coordinate** (rfl). -/
theorem horizontalSupportCoordinates_eq (j : HorizontalSupportIndex C hregular hdim σ p hp) :
    horizontalSupportCoordinates C hregular hdim σ hSmooth P A hConnected p hp j =
      horizontalSupportCoordinatesAt C hregular hdim σ hSmooth P A hConnected p hp j :=
  rfl

theorem horizontalGreenCoordinates_eq_1 : type_of%
    (pimEq% FaltingsRRActualHorizontalPointGreenNorm
      actualRRHorizontalPointOriginalGreenCoordinates.eq_1) :=
  pimEq% FaltingsRRActualHorizontalPointGreenNorm
    actualRRHorizontalPointOriginalGreenCoordinates.eq_1

theorem horizontalSupportAtChart_eq_1 : type_of%
    (pimEq% FaltingsRRActualHorizontalSelectedSupportCoordinate
      actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart.eq_1) :=
  pimEq% FaltingsRRActualHorizontalSelectedSupportCoordinate
    actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart.eq_1

end PartitionGreenDatum
end ArithCoh.Faltings.RR

/-! ## Appended for roadmap M5f (lane Λ, rr/FaltingsLambda*.lean)

Public names used by the word-independence files `FaltingsLambdaWordMoves` and
`FaltingsLambdaMetricWord`:
* `RR.verticalConsPullbackIso`: the actual vertical cons isomorphism
  O(d_p·p)_w ⊗ Tail ≅ Tail on the complex fibre (`FaltingsRRActualVerticalFoldHead`). The
  d3 transport `faltingsLambdaVerticalTransport` is its determinant transport (by `rfl`);
* `RR.integerPrimeSheaf_locallyRankOne`, `RR.finiteSheafList_locallyRankOne`.
-/
local macro "unfoldLambdaWord%" m:ident n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore m.getId
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

theorem integerPrimeSheaf_locallyRankOne (p : RR.Prime C) (z : ℤ) :
    LocallyRankOne (integerPrimeSheaf C hregular hdim p z) :=
  (unfoldLambdaWord% FaltingsRRActualSignedDivisorLines
    actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p z

theorem finiteSheafList_locallyRankOne (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C)) :
    LocallyRankOne (finiteSheafList C hregular hdim d ps) :=
  (unfoldLambdaWord% FaltingsRRActualSignedDivisorLines
    actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps

/-- The actual vertical cons isomorphism on the complex fibre: for a vertical prime `p`,
`(O(d_p·p) ⊗ Tail[d, ps])_w ≅ Tail[d, ps]_w`. -/
abbrev verticalConsPullbackIso (σ : K →+* ℂ) (d : RR.Prime C →₀ ℤ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) (ps : List (RR.Prime C)) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
        (finiteSheafList C hregular hdim d (p :: ps)) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj
        (finiteSheafList C hregular hdim d ps) :=
  (unfoldLambdaWord% FaltingsRRActualVerticalFoldHead
    actualRRFiniteSheafList_vertical_consPullbackIso) C hregular hdim σ d p hp ps

end ArithCoh.Faltings.RR

/-! ### Appended for roadmap M5f (lane Λ): literal carrier constants

Term macros that elaborate to the private carrier constants THEMSELVES (not to abbrev
aliases). Terms built with them are syntactically identical to the terms of the d3 interface
rr/FaltingsIfaceLambdaMetric.lean; with the `RR.*` abbrev aliases the kernel instead unfolds
the complex pullback functor when it compares the two (≈ 30–60 s per comparison).
* `faltingsLambdaPrime%`: the type of prime divisors (`actualRRPrime`);
* `faltingsLambdaTail%`: the literal tensor fold `actualRRFiniteSheafList`;
* `faltingsLambdaIntegerPrimeSheaf%`: `actualRRIntegerPrimeSheaf`;
* `faltingsLambdaVerticalConsIso%`: `actualRRFiniteSheafList_vertical_consPullbackIso`.
-/
macro "faltingsLambdaPrime%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrime)
macro "faltingsLambdaTail%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList)
macro "faltingsLambdaIntegerPrimeSheaf%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRIntegerPrimeSheaf)
macro "faltingsLambdaVerticalConsIso%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList_vertical_consPullbackIso)

/-! ## Appended for M5b, the finite norm formula (rr/FaltingsArakelovPrincipalNormFormula*.lean)

Public names for the two private ingredients of `actualRRDistinctPrimeFiniteIntersection`
(module `FaltingsRRActualIntersection`):
* `RR.primeIdealAt C p x` (the private `actualRRPrimeIdealAt`): the localization at `x` of the
  ideal of the closure of `p` in a fixed affine chart; `RR.primeIdealAt_spec` exhibits it as
  `(ker (primeImmersion p).app U).map germ_U` for an affine `U ∋ x`;
* `RR.distinctPrimeMeetingSupport C hdim p q hpq` (the private
  `actualRRDistinctPrimeMeeting_support`), with `RR.distinctPrimeMeetingSupport_mem_iff`
  (`x ∈ support ↔ x ∈ closure {p} ∩ closure {q}`);
* `RR.distinctPrimeFiniteIntersection_eq`: the unfolding of the finite intersection.
-/
local macro "unfoldNormMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unfoldNormIntersection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unfoldNormLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The localized prime-closure ideal at a point (the private `actualRRPrimeIdealAt`). -/
abbrev primeIdealAt (p : RR.Prime C) (x : C.X) : Ideal (C.X.presheaf.stalk x) :=
  (unfoldNormIntersection% actualRRPrimeIdealAt) C p x

/-- `primeIdealAt p x` is the localization of the kernel of `(primeImmersion p).app U` for an
affine open `U ∋ x` (the fixed chart). -/
theorem primeIdealAt_spec (p : RR.Prime C) (x : C.X) :
    ∃ (U : C.X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U),
      primeIdealAt C p x =
        (RingHom.ker ((primeImmersion C p).app U).hom).map (C.X.presheaf.germ U x hx).hom := by
  refine ⟨_, ((unfoldNormIntersection% actualRRStalkChart) C x).1.2,
    ((unfoldNormIntersection% actualRRStalkChart) C x).2, ?_⟩
  have h := Scheme.Hom.ker_apply (primeImmersion C p) ((unfoldNormIntersection% actualRRStalkChart) C x).1
  rw [(unfoldNormLines% actualRRPrimeImmersion_kernel) C p] at h
  change ((((unfoldNormLines% actualRRPrimeClosureIdeal) C p).ideal
    ((unfoldNormIntersection% actualRRStalkChart) C x).1)).map _ = _
  rw [h]

/-- The finite meeting support of two distinct primes (the private
`actualRRDistinctPrimeMeeting_support`). -/
abbrev distinctPrimeMeetingSupport (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : RR.Prime C) (hpq : p ≠ q) : Finset C.X :=
  (unfoldNormMeeting% actualRRDistinctPrimeMeeting_support) C hdim p q hpq

theorem distinctPrimeMeetingSupport_mem_iff
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : RR.Prime C) (hpq : p ≠ q) (x : C.X) :
    x ∈ distinctPrimeMeetingSupport C hdim p q hpq ↔
      x ∈ closure ({p.1} : Set C.X) ∧ x ∈ closure ({q.1} : Set C.X) := by
  have e : x ∈ distinctPrimeMeetingSupport C hdim p q hpq ↔
      x ∈ ((distinctPrimeMeetingSupport C hdim p q hpq : Finset C.X) : Set C.X) := Iff.rfl
  rw [e, (unfoldNormMeeting% actualRRDistinctPrimeMeeting_support_coe) C hdim p q hpq]
  change x ∈ Set.range (CategoryTheory.Limits.pullback.fst
    ((unfoldNormMeeting% actualRRPrimeImmersion) C p)
    ((unfoldNormMeeting% actualRRPrimeImmersion) C q) ≫
      (unfoldNormMeeting% actualRRPrimeImmersion) C p) ↔ _
  rw [Scheme.Pullback.range_fst_comp, (unfoldNormMeeting% actualRRPrimeImmersion_range) C p,
    (unfoldNormMeeting% actualRRPrimeImmersion_range) C q]
  rfl

/-- **Unfolding of the actual finite intersection** in the public names. -/
theorem distinctPrimeFiniteIntersection_eq
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : RR.Prime C) (hpq : p ≠ q) :
    RiemannRochConstruction.actualRRDistinctPrimeFiniteIntersection C hdim p q hpq =
      ∑ x ∈ distinctPrimeMeetingSupport C hdim p q hpq,
        ((Module.length (C.X.presheaf.stalk x)
          ((C.X.presheaf.stalk x) ⧸ (primeIdealAt C p x ⊔ primeIdealAt C q x))).toNat : ℝ) *
          Real.log (ArithCoh.Faltings.Calculus.surfacePointResidueCard C.X x : ℝ) := rfl

end ArithCoh.Faltings.RR
