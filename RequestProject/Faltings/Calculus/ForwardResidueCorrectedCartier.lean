import RequestProject.Faltings.Calculus.ForwardLocalCartierAdditivity

/-!
# Faltings 1984 §2: CORRECT geometric residue-field intersection weights

A closed point x on an arithmetic surface can have residue degree
[κ(x):κ(v)] > 1 over the prime v of O_K. Thus
  length_{O_{X,x}} O_{X,x}/(f,g) * log #κ(v)
is generally NOT the arithmetic local intersection contribution.
The correct coefficient is
  length_{O_{X,x}} O_{X,x}/(f,g) * log #κ(x).

This file takes the residue field from the ACTUAL scheme stalk via
A / maximalIdeal A, rather than suppressing the residue extension
degree. The finite index Z must consist of genuine closed intersection
points with finite residue fields; that finiteness is explicitly
a separate geometric hypothesis on the source.

Symmetry and finite Cartier-product additivity are derived from
the existing scheme-stalk quotient theorems. The finite diagonal
self-intersection remains a separate geometric adjunction input.
No global arithmetic intersection/RR theorem is assumed.

Comparison with base-prime weights requires the independent
residue cardinality identity #κ(x)=#κ(v)^[κ(x):κ(v)];
that identity is *not* silently assumed from projectivity.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Z Prime : Type*} [Fintype Z] [Fintype Prime] [DecidableEq Prime]

/-- The ACTUAL residue-field cardinality at a scheme point x.
For the source's finite intersection points, this quotient field
must be finite; otherwise Nat.card returns zero, so this
construction is used only with an explicit finite-residue witness. -/
noncomputable def surfacePointResidueCard
    (X : Scheme) (x : X) : ℕ :=
  Nat.card (X.presheaf.stalk x ⧸
    IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- Arithmetic finite intersection with the CORRECT point-residue
logarithmic weight, not the base-prime log unless residue degree=1. -/
noncomputable def schemeFiniteResidueIntersection
    (X : Scheme) (point : Z → X)
    (f d : (z : Z) → X.presheaf.stalk (point z)) : ℝ :=
  ∑ z : Z,
    ((finiteCartierIntersectionAt X (point z) (f z) (d z)).toNat : ℝ) *
      Real.log (surfacePointResidueCard X (point z) : ℝ)

/-- Genuine residue-weighted finite intersection additivity, using the
previously established Cartier-quotient exact sequence. No abstract
bilinearity of an intersection pairing is an input. -/
theorem schemeFiniteResidueIntersection_mul_left
    (X : Scheme) (point : Z → X)
    (f g d : (z : Z) → X.presheaf.stalk (point z))
    (hResidueFinite : ∀ z,
      Finite (X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk
          (firstIdeal (X.presheaf.stalk (point z)) (d z)) (g z)))
    (hFiniteF : ∀ z,
      finiteCartierIntersectionAt X (point z) (f z) (d z) ≠ ⊤)
    (hFiniteG : ∀ z,
      finiteCartierIntersectionAt X (point z) (g z) (d z) ≠ ⊤) :
    schemeFiniteResidueIntersection X point
        (schemeCartierEquationProduct X point f g) d =
      schemeFiniteResidueIntersection X point f d +
        schemeFiniteResidueIntersection X point g d := by
  unfold schemeFiniteResidueIntersection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [schemeCartierIntersectionAt_toNat_mul_left
    X point f g d hRegular hFiniteF hFiniteG z]
  push_cast
  ring

/-- The original geometric residue-normalized finite prime-pair
kernel: only distinct Cartier components are evaluated by quotient
length; diagonal self-intersection is supplied separately. -/
noncomputable def schemeResidueFinitePrimeKernel
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (p q : Prime) : ℝ :=
  if p = q then selfFinite p else
    ∑ z : Z,
      (schemeCartierMultiplicity X point equation p q z : ℝ) *
        Real.log (surfacePointResidueCard X (point z) : ℝ)

/-- Symmetry is proved from the original scheme's Cartier quotient
symmetry. There is no independent global-symmetry hypothesis. -/
theorem schemeResidueFinitePrimeKernel_symm
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (p q : Prime) :
    schemeResidueFinitePrimeKernel X point equation selfFinite p q =
      schemeResidueFinitePrimeKernel X point equation selfFinite q p := by
  by_cases hpq : p = q
  · subst q
    rfl
  · unfold schemeResidueFinitePrimeKernel
    rw [if_neg hpq, if_neg (fun h => hpq h.symm)]
    apply Finset.sum_congr rfl
    intro z _
    rw [schemeCartierMultiplicity_symm X point equation p q z]

/-- The complete prime-pair arithmetic kernel with the correct finite
point-residue cardinality and the already source-normalized Green
contribution at real/complex infinite places. -/
noncomputable def schemeResidueTotalKernel
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  schemeResidueFinitePrimeKernel X point equation selfFinite p q +
    greenArithmeticKernel green p q

/-- With Green reciprocity at infinity, the corrected TOTAL kernel is
symmetric because finite Cartier lengths are symmetric. -/
theorem schemeResidueTotalKernel_symm
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (p q : Prime) :
    schemeResidueTotalKernel X point equation selfFinite green p q =
      schemeResidueTotalKernel X point equation selfFinite green q p := by
  unfold schemeResidueTotalKernel
  rw [schemeResidueFinitePrimeKernel_symm X point equation selfFinite p q,
    greenArithmeticKernel_symm green hGreen p q]

/-- Forward §2 on the ORIGINAL projective arithmetic surface: the full
integer-finite/real-infinite Arakelov pairing is symmetric using genuine
finite point-residue weights. hFinite/hResidueFinite make the use of
toNat and Nat.card geometrically meaningful, rather than formal zero
for infinity. -/
theorem projectiveCurveResidueArakelovPairing_symm
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt C.X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (hResidueFinite : ∀ z,
      Finite (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        degree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        degree E D := by
  exact arakelovPairingReverse_symm
    (schemeResidueTotalKernel C.X point equation selfFinite green)
    degree
    (schemeResidueTotalKernel_symm C.X point equation selfFinite green hGreen)
    D E

/-- Residue-cardinality relation translates the actual point weight
to base-place weights with the residue-extension multiplicity. This
requires ONLY the cardinality relation, not a pre-supplied equality
of arithmetic intersection values. -/
theorem surfacePointResidueLog_base_norm
    (X : Scheme) (point : Z → X)
    (P : Z → Ideal (𝓞 K)) (residueDegree : Z → ℕ)
    (hCard : ∀ z,
      surfacePointResidueCard X (point z) =
        Nat.card (𝓞 K ⧸ P z) ^ residueDegree z)
    (z : Z) :
    Real.log (surfacePointResidueCard X (point z) : ℝ) =
      (residueDegree z : ℝ) * Real.log (Nat.card (𝓞 K ⧸ P z) : ℝ) := by
  rw [hCard z, Nat.cast_pow, Real.log_pow]

/-- Comparison of actual point-residue intersection sums with the
CORRECT residue-degree-weighted arithmetic-base formula. -/
theorem schemeFiniteResidueIntersection_eq_base_norm
    (X : Scheme) (point : Z → X)
    (P : Z → Ideal (𝓞 K)) (residueDegree : Z → ℕ)
    (hCard : ∀ z,
      surfacePointResidueCard X (point z) =
        Nat.card (𝓞 K ⧸ P z) ^ residueDegree z)
    (f d : (z : Z) → X.presheaf.stalk (point z)) :
    schemeFiniteResidueIntersection X point f d =
      ∑ z : Z,
        ((finiteCartierIntersectionAt X (point z) (f z) (d z)).toNat : ℝ) *
          ((residueDegree z : ℝ) *
            Real.log (Nat.card (𝓞 K ⧸ P z) : ℝ)) := by
  unfold schemeFiniteResidueIntersection
  apply Finset.sum_congr rfl
  intro z _
  rw [surfacePointResidueLog_base_norm X point P residueDegree hCard z]


/-- The CORRECT point-residue finite kernel is unchanged under unit
changes of its original local Cartier defining equations. This is
derived from genuine scheme-stalk quotient isomorphisms, not assumed. -/
theorem schemeResidueFinitePrimeKernel_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (units : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (selfFinite : Prime → ℝ)
    (p q : Prime) :
    schemeResidueFinitePrimeKernel X point
        (schemeCartierUnitFrameChange X point equation units)
        selfFinite p q =
      schemeResidueFinitePrimeKernel X point equation selfFinite p q := by
  unfold schemeResidueFinitePrimeKernel
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [if_neg hpq]
    apply Finset.sum_congr rfl
    intro z _
    rw [schemeCartierMultiplicity_frame_change
      X point equation units p q z]

/-- Genuine residue-normalized finite/Green kernel frame change. -/
theorem schemeResidueTotalKernel_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (units : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    schemeResidueTotalKernel X point
        (schemeCartierUnitFrameChange X point equation units)
        selfFinite green p q =
      schemeResidueTotalKernel X point equation selfFinite green p q := by
  unfold schemeResidueTotalKernel
  rw [schemeResidueFinitePrimeKernel_frame_change X point
    equation units selfFinite p q]

/-- Full §2 pairing is invariant under local frame changes at all
chosen finite intersection stalks, using ACTUAL residue fields. -/
theorem schemeResidueArakelovPairing_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (units : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (schemeResidueTotalKernel X point
          (schemeCartierUnitFrameChange X point equation units)
          selfFinite green) degree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel X point equation selfFinite green)
        degree D E := by
  have hKernel :
      schemeResidueTotalKernel X point
        (schemeCartierUnitFrameChange X point equation units)
        selfFinite green =
      schemeResidueTotalKernel X point equation selfFinite green := by
    funext p q
    exact schemeResidueTotalKernel_frame_change
      X point equation units selfFinite green p q
  rw [hKernel]

end ArithCoh.Faltings.Calculus
