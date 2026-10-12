import RequestProject.Faltings.Calculus.FiniteCartierIntersectionArtinian
import RequestProject.Faltings.Calculus.ForwardResidueReverseGlue

/-!
# Faltings 1984, §2 — isolated intersections in the CORRECT residue kernel

The concurrent forward proof now uses the actual surface-point residue
weight log #κ(x), rather than log #κ(v) without the extension degree.
This file attaches the new commutative-algebra finiteness producer
DIRECTLY to that corrected kernel and its §1 height-one chart.

The proved step is:
  Noetherian stalk + Krull-dimension-zero two-Cartier quotient
      -> Artinian quotient -> finite module length
      -> actual natural multiplicity -> corrected residue intersection.

The proofs do not replace log #κ(x) by log #κ(v) and do not assume
the intersection-length conclusion. The geometric hypotheses remain:
Noetherian original surface stalks, isolated/proper intersection
of the specified DISTINCT components, finite residue fields,
and the independently normalized diagonal self-intersection
and Green term. No invalid diagonal length A/(f,f) is used.

This is a targeted producer, not another conditional RR or zeta
statement. Do not count it as kernel-verified until a focused build
and axioms audit pass.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The CORRECT residue-field-normalized arithmetic intersection is
additive for an actual Cartier product. The previous finite-length
premises are now consequences of geometric zero-dimensionality. -/
theorem schemeFiniteResidueIntersection_mul_left_of_zeroDim
    (X : Scheme) (point : Z → X)
    (f g d : (z : Z) → X.presheaf.stalk (point z))
    (hNoetherian : ∀ z : Z,
      IsNoetherianRing (X.presheaf.stalk (point z)))
    (hResidueFinite : ∀ z,
      Finite (X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk
          (firstIdeal (X.presheaf.stalk (point z)) (d z)) (g z)))
    (hDimF : ∀ z : Z,
      Ring.KrullDimLE 0
        ((X.presheaf.stalk (point z)) ⧸
          intersectionIdeal (X.presheaf.stalk (point z)) (f z) (d z)))
    (hDimG : ∀ z : Z,
      Ring.KrullDimLE 0
        ((X.presheaf.stalk (point z)) ⧸
          intersectionIdeal (X.presheaf.stalk (point z)) (g z) (d z))) :
    schemeFiniteResidueIntersection X point
        (schemeCartierEquationProduct X point f g) d =
      schemeFiniteResidueIntersection X point f d +
        schemeFiniteResidueIntersection X point g d := by
  apply schemeFiniteResidueIntersection_mul_left
    X point f g d hResidueFinite hRegular
  · intro z
    letI : IsNoetherianRing (X.presheaf.stalk (point z)) :=
      hNoetherian z
    exact finiteCartierIntersectionAt_ne_top_of_zeroDim
      X (point z) (f z) (d z) (hDimF z)
  · intro z
    letI : IsNoetherianRing (X.presheaf.stalk (point z)) :=
      hNoetherian z
    exact finiteCartierIntersectionAt_ne_top_of_zeroDim
      X (point z) (g z) (d z) (hDimG z)

/-- In the full original §1-to-§2 gluing theorem, geometric
zero-dimensionality DISCHARGES the preceding arbitrary finite-length
certificate without losing surface-point residue-degree factors.

The conclusions are the original actual-height-one-chart pairing
identity, symmetry from Cartier swaps and Green reciprocity, and
invariance under all local Cartier unit-frame changes in the
fixed finite support chart. None of these is a premise. -/
theorem originalSurface_residue_forward_reverse_glue_of_zeroDim
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hNoetherian : ∀ z : Z,
      IsNoetherianRing (C.X.presheaf.stalk (point z)))
    (hProper : ∀ p q : Prime, p ≠ q → ∀ z : Z,
      Ring.KrullDimLE 0
        ((C.X.presheaf.stalk (point z)) ⧸
          intersectionIdeal (C.X.presheaf.stalk (point z))
            (equation p z) (equation q z)))
    (hResidueFinite : ∀ z,
      Finite (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (globalKernel :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (globalDegree : section1HeightOnePoint C.X → ℝ)
    (chartDegree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hLocalKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      globalKernel (chart p) (chart q) =
        schemeResidueTotalKernel C.X point equation selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = chartDegree p)
    (hDegreeE : ∀ p ∈ E.1.support,
      globalDegree (chart p) = chartDegree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart E) =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E)
    ∧
    (arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree E D)
    ∧
    (∀ units : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ,
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point
          (schemeCartierUnitFrameChange C.X point equation units)
          selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E) := by
  apply originalSurface_residue_forward_reverse_glue
    C chart point equation ?_ hResidueFinite
    selfFinite green hGreen globalKernel globalDegree
    chartDegree D E hLocalKernel hDegreeD hDegreeE
  intro p q hpq z
  letI : IsNoetherianRing (C.X.presheaf.stalk (point z)) :=
    hNoetherian z
  exact finiteCartierIntersectionAt_ne_top_of_zeroDim
    C.X (point z) (equation p z) (equation q z)
    (hProper p q hpq z)

end ArithCoh.Faltings.Calculus
