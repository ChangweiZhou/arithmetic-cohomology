import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalDegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Faltings 1984 §2 — genuinely local arithmetic mass of the original finite Cartier fibre

Let E be the original DRR finite-flat effective Cartier divisor on the
arithmetic surface, v a nonzero base prime and
T_v := Γ(E.D,⊤) ⊗[O_K] κ(v).

ForwardOriginalFibreCardinalDegree proves the EXACT arithmetic norm:
    log #Γ(W_v,⊤) = dim_(κ(v)) T_v · log #(O_K/v).

ForwardOriginalFibreLocalDegreeSum proves the EXACT Artinian
localization decomposition, WITHOUT reducedness:
    dim_(κ(v)) T_v = Σ_(q : Spec T_v) dim_(κ(v)) (T_v)_q.

We now combine these actual source-specific facts:

  log #Γ(W_v,⊤) =
     Σ_(q : Spec T_v)
       dim_(κ(v)) (T_v)_q · log #(O_K/v).

The logarithmic weights are from the TRUE number-field base ideal,
and each local factor includes nilpotent thickness. Nothing assumes
residue extension degree one.

This is NOT the final Cartier intersection formula
  Σ_x length_{O_X,x} O_X,x/(I_H+I_v) · log #κ(x).
To identify the two one must still prove the ambient vertical
surface-ideal localization comparison, and the local length vs
residue-degree formula. Keeping these separate prevents a fictitious
proof of Faltings RR from a mere Artinian product decomposition.

Source-only Lean WIP, not yet compiled or kernel-audited.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The actual finite-prime weighted mass of a LOCAL factor of the
original horizontal divisor's true scheme fibre. No artificial
point-index, selected norm, local length or intersection pairing. -/
noncomputable def originalHorizontal_localFibreArithmeticMass
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    PrimeSpectrum
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) → ℝ := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  intro q
  exact (finiteAlgebra_localFinrank
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))
    (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) q : ℝ) *
    Real.log (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ)

/-- The source's *actual* finite special-fibre arithmetic mass is
the finite sum of the prime-localized algebra dimensions times
the logarithmic base norm. All identities are inherited from
the original geometric fibre and pinned finite-field algebra,
not from a conjectural intersection pairing. -/
theorem originalHorizontal_actualFibre_globalLogCard_eq_sum_localMass
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    Real.log
      (Nat.card
        Γ(originalHorizontalVerticalMeetingScheme C E
          (originalFiniteBasePrime v), ⊤) : ℝ) =
      ∑ q : PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)),
        originalHorizontal_localFibreArithmeticMass C E v q := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Finite
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : IsArtinianRing
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    isArtinian_of_finite
  letI : Fintype
      (PrimeSpectrum (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))) := Fintype.ofFinite _
  rw [originalHorizontal_actualFibre_globalLogCard_eq_finrank_logNorm C E v]
  rw [originalHorizontal_fibreTensor_finrank_eq_sum_local C E v]
  simp only [originalHorizontal_localFibreArithmeticMass,
    Nat.cast_sum, Finset.sum_mul]

end ArithCoh.Faltings.Calculus
