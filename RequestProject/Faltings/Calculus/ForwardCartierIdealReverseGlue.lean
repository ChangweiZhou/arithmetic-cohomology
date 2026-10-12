import RequestProject.Faltings.Calculus.ForwardCartierIdealAtlas
import RequestProject.Faltings.Calculus.ForwardIsolatedRadicalCartier

/-!
# Faltings 1984 forward §2: original Cartier IDEALS meet reverse Weil pairing

The prior §2 forward/reverse join accepted an arbitrary chosen local
equation f_p at every closed intersection point. Here the input is the
actual local DIVISOR IDEAL I_p(x), and only its intrinsic principal
property is used to construct an equation. In particular:

  I_p(x), I_q(x) -> I_p(x)+I_q(x) -> actual quotient length,
  then weight by the original residue field #kappa(x).

The finite pairwise kernel is defined WITHOUT any local generator.
The bridge proves it agrees with the existing equation-based source,
and uses the prior Noetherian/Artinian producer for isolated
intersections. Its final displayed theorem establishes pairing
compatibility and symmetry on the original height-one Weil chart.
Independence from arbitrary local generators is established by the
separate theorem `schemeResidueArakelovPairing_eq_of_same_ideals`
in ForwardCartierIdealAtlas; no third field or conclusion is hidden.

The remaining geometric inputs are the actual ideal-stalk assignment
of a Weil prime, local PRINCIPALITY on the original REGULAR surface,
the unit-or-isolated-radical condition for distinct primes, and
proper closed finite support. No number-valued intersection
multiplicity, global symmetry, or RR/Noether statement is assumed.

No compilation has run: this is a source-only forward milestone.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- Source-correct finite Cartier self/other kernel, using ONLY intrinsic
local ideals. For distinct divisors this is the original finite module
length of A/(I_p+I_q), multiplied by the actual residue-field log size.
The diagonal remains a separate adjunction input. -/
noncomputable def schemeCartierIdealResidueFiniteKernel
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (selfFinite : Prime → ℝ) (p q : Prime) : ℝ :=
  if p = q then selfFinite p else
    ∑ z : Z,
      ((schemeCartierIdealIntersectionLength X point ideals p q z).toNat : ℝ) *
        Real.log (surfacePointResidueCard X (point z) : ℝ)

/-- Add the already-identified archimedean Green factor, retaining
the exact real/complex infinite-place weights. -/
noncomputable def schemeCartierIdealResidueTotalKernel
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  schemeCartierIdealResidueFiniteKernel X point ideals selfFinite p q +
    greenArithmeticKernel green p q

/-- The equations PRODUCED from the actual principal ideals yield
the very same arithmetic finite kernel. No isometry, intersection
comparison or multiplicity identity is a premise. -/
theorem schemeCartierIdealResidueKernel_eq_selected
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (selfFinite : Prime → ℝ) (p q : Prime) :
    schemeCartierIdealResidueFiniteKernel X point ideals selfFinite p q =
      schemeResidueFinitePrimeKernel X point
        (schemeCartierEquationOfIdeal X point ideals hPrincipal)
        selfFinite p q := by
  unfold schemeCartierIdealResidueFiniteKernel
    schemeResidueFinitePrimeKernel
  by_cases hpq : p = q
  · subst q
    simp
  · simp only [if_neg hpq]
    apply Finset.sum_congr rfl
    intro z _
    change
      ((schemeCartierIdealIntersectionLength X point ideals p q z).toNat : ℝ) *
          Real.log (surfacePointResidueCard X (point z) : ℝ) =
        ((finiteCartierIntersectionAt X (point z)
          (schemeCartierEquationOfIdeal X point ideals hPrincipal p z)
          (schemeCartierEquationOfIdeal X point ideals hPrincipal q z)).toNat : ℝ) *
          Real.log (surfacePointResidueCard X (point z) : ℝ)
    rw [schemeCartierEquationOfIdeal_length
      X point ideals hPrincipal p q z]

/-- Complete finite + archimedean kernel comparison; this equation is
DERIVED by independent geometry and finite sums. -/
theorem schemeCartierIdealResidueTotalKernel_eq_selected
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    schemeCartierIdealResidueTotalKernel X point ideals
        selfFinite green p q =
      schemeResidueTotalKernel X point
        (schemeCartierEquationOfIdeal X point ideals hPrincipal)
        selfFinite green p q := by
  unfold schemeCartierIdealResidueTotalKernel
    schemeResidueTotalKernel
  rw [schemeCartierIdealResidueKernel_eq_selected
    X point ideals hPrincipal selfFinite p q]

/-- Original §1-to-§2 forward/reverse bridge now based on actual
Cartier IDEAL stalks, not an arbitrary local equation table.

hProper is an ideal-theoretic local condition, expressed WITHOUT
selecting generators:
  I_p(x)+I_q(x)=A_x, or radical(I_p(x)+I_q(x))=m_x.

The source's first alternative covers absent intersections; the
second allows arbitrary higher finite multiplicities, not just
transversality. The proof constructs the equations from hPrincipal,
derives their proper finite length, and reuses the corrected global
pairing connection. -/
theorem originalSurface_forward_reverse_glue_from_Cartier_ideals
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) C.X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (hProper : ∀ p q, p ≠ q → ∀ z,
      ideals p z ⊔ ideals q z = ⊤ ∨
      (ideals p z ⊔ ideals q z).radical =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))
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
        schemeCartierIdealResidueTotalKernel C.X point
          ideals selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = chartDegree p)
    (hDegreeE : ∀ p ∈ E.1.support,
      globalDegree (chart p) = chartDegree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart E) =
      arakelovPairingReverse
        (schemeCartierIdealResidueTotalKernel C.X point
          ideals selfFinite green)
        chartDegree D E)
    ∧
    (arakelovPairingReverse
        (schemeCartierIdealResidueTotalKernel C.X point
          ideals selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeCartierIdealResidueTotalKernel C.X point
          ideals selfFinite green)
        chartDegree E D) := by
  let eqn := schemeCartierEquationOfIdeal C.X point ideals hPrincipal
  have hEquation (p : Prime) (z : Z) :
      Ideal.span {eqn p z} = ideals p z :=
    schemeCartierEquationOfIdeal_span C.X point ideals hPrincipal p z
  have hProperEq (p q : Prime) (hpq : p ≠ q) (z : Z) :
      intersectionIdeal (C.X.presheaf.stalk (point z))
          (eqn p z) (eqn q z) = ⊤ ∨
      (intersectionIdeal (C.X.presheaf.stalk (point z))
          (eqn p z) (eqn q z)).radical =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)) := by
    rw [schemeCartierPairIdeal_eq_sup C.X point ideals eqn hEquation p q z]
    exact hProper p q hpq z
  have hK (p q : Prime) :
      schemeCartierIdealResidueTotalKernel C.X point
        ideals selfFinite green p q =
      schemeResidueTotalKernel C.X point eqn
        selfFinite green p q :=
    schemeCartierIdealResidueTotalKernel_eq_selected C.X point
      ideals hPrincipal selfFinite green p q
  have hChart : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      globalKernel (chart p) (chart q) =
        schemeResidueTotalKernel C.X point eqn
          selfFinite green p q := by
    intro p hp q hq
    calc
      _ = schemeCartierIdealResidueTotalKernel C.X point
            ideals selfFinite green p q := hLocalKernel p hp q hq
      _ = _ := hK p q
  have hGlue := originalSurface_residue_forward_reverse_glue_of_radical
      C chart point eqn hProperEq hResidueFinite selfFinite green
      hGreen globalKernel globalDegree chartDegree D E
      hChart hDegreeD hDegreeE
  have hKernel :
      schemeCartierIdealResidueTotalKernel C.X point
          ideals selfFinite green =
        schemeResidueTotalKernel C.X point eqn selfFinite green := by
    funext p q
    exact hK p q
  rw [← hKernel] at hGlue
  exact ⟨hGlue.1, hGlue.2.1⟩

end ArithCoh.Faltings.Calculus
