import RequestProject.Faltings.Calculus.ForwardOriginalFullVerticalHeightOneByKrull
import RequestProject.Faltings.Calculus.ForwardOriginalFullVerticalWeilDivisor
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalWeilOrder
import Mathlib.Data.Finsupp.Defs

/-!
# Faltings §2 — the FULL vertical Weil divisor has EXACT component support

The preceding forward files constructed a genuine integral
finite-support Weil divisor from ALL irreducible components
of the true original nonzero vertical fibre X_v.

It is mathematically important to prove this finite
support is EXACTLY the component-generic point set:
we must not inadvertently erase components whose
coefficient vanishes after casting a DVR valuation to
ℕ and then ℤ.

Here this is settled directly from the ORIGINAL geometry:
  * C.flat proves the pulled-back uniformizer is nonzero;
  * because y is above v, it lies in the maximal ideal
    of the true local DVR O_(X,y);
  * the normalized original valuation is therefore
    STRICTLY POSITIVE (not only finite);
  * `globalMultiplicity_correct` says the ℕ
    coefficient is the exact finite DVR order, so it
    is also STRICTLY POSITIVE;
  * `Finsupp.onFinset` therefore retains ALL original
    geometric irreducible components, not just a subset.

The final support equality is

  support(X_v^(Weil))
    = { global generic points of all IrrComp(X_v) }.

Unlike an E-visible divisor, it includes every
component of a reducible fibre whether or not
the horizontal DRR divisor E intersects it.

This does NOT assert Green-metric normalization,
intersection symmetry or Riemann–Roch.
Regular-integral model / generic codimension-one
hypotheses are still represented truthfully.

Source-only Lean WIP, no compilation/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual original global vertical Weil multiplicity
is a POSITIVE natural number at each true vertical
DVR point, not merely a finite extended-natural.

This uses the DERIVED positivity and finite-normalization
theorems of the original global DVR order. -/
theorem originalVerticalWeil_globalMultiplicity_pos
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] :
    0 < originalVerticalWeil_globalMultiplicity C v y hy := by
  by_contra h
  have hmZero :
      originalVerticalWeil_globalMultiplicity C v y hy = 0 :=
    Nat.eq_zero_of_not_pos h
  have hOrderZero :
      originalVerticalWeil_globalOrder C v y hy = 0 := by
    rw [originalVerticalWeil_globalMultiplicity_correct, hmZero]
    simp
  have hPos : 0 < originalVerticalWeil_globalOrder C v y hy :=
    originalVerticalWeil_globalOrder_pos C v y hy
  rw [hOrderZero] at hPos
  exact (lt_irrefl (0 : ℕ∞)) hPos

/-- Every ACTUAL generic component η of the full
original special fibre receives EXACTLY its intrinsic
global DVR coefficient in the constructed integral
Weil divisor (no independently supplied weight). -/
theorem originalVerticalFibre_fullWeilDivisor_coeff_generic
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)]
    (η : genericPoints (C.f.fiber (originalFiniteBasePrime v))) :
    (originalVerticalFibre_fullWeilDivisor C v hCodim)
      (originalVerticalFibre_componentWeilPoint C v hCodim η) =
    (originalVerticalWeil_globalMultiplicity C v
      (originalVerticalFibre_componentWeilPoint C v hCodim η).1
      (originalVerticalFibre_fullWeilSupport_overPrime C v hCodim
        (originalVerticalFibre_componentWeilPoint C v hCodim η)
          ⟨η, rfl⟩) : ℤ) := by
  classical
  unfold originalVerticalFibre_fullWeilDivisor
  simp only [Finsupp.onFinset_apply,
    dif_pos (show
      originalVerticalFibre_componentWeilPoint C v hCodim η ∈
        originalVerticalFibre_fullWeilSupport C v hCodim from
      ⟨η, rfl⟩)]

/-- The actual finite-support Weil divisor retains EVERY
geometric irreducible component of the original whole
vertical fibre with POSITIVE integral multiplicity.
No zero coefficients are silently introduced on the
true component set. -/
theorem originalVerticalFibre_fullWeilDivisor_support_eq
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    ((originalVerticalFibre_fullWeilDivisor C v hCodim).support :
        Set (section1HeightOnePoint C.X)) =
      originalVerticalFibre_fullWeilSupport C v hCodim := by
  classical
  apply Set.Subset.antisymm
  · exact originalVerticalFibre_fullWeilDivisor_support_subset
      C v hCodim
  · intro y hy
    obtain ⟨η, rfl⟩ := hy
    apply Finsupp.mem_support_iff.mpr
    rw [originalVerticalFibre_fullWeilDivisor_coeff_generic]
    have hOver :
        C.f (originalVerticalFibre_componentWeilPoint C v hCodim η).1 =
          originalFiniteBasePrime v :=
      originalVerticalFibre_fullWeilSupport_overPrime C v hCodim
        (originalVerticalFibre_componentWeilPoint C v hCodim η)
        ⟨η, rfl⟩
    have hp : 0 <
        originalVerticalWeil_globalMultiplicity C v
          (originalVerticalFibre_componentWeilPoint C v hCodim η).1
          hOver :=
      originalVerticalWeil_globalMultiplicity_pos C v
        (originalVerticalFibre_componentWeilPoint C v hCodim η).1
        hOver
    exact_mod_cast (Nat.ne_of_gt hp)

/-- The original FULL vertical formal-Arakelov object has
exactly the complete vertical Weil finite part, and its
archimedean coefficient is zero. These are definitional
facts about the existing includeFinite constructor,
not a Green normalization assertion. -/
theorem originalVerticalFibre_fullArakelovDivisor_parts
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    (originalVerticalFibre_fullArakelovDivisor C v hCodim).1 =
        originalVerticalFibre_fullWeilDivisor C v hCodim ∧
      (originalVerticalFibre_fullArakelovDivisor C v hCodim).2 =
        (0 : NumberField.InfinitePlace K → ℝ) :=
  ⟨rfl, rfl⟩

end ArithCoh.Faltings.Calculus
