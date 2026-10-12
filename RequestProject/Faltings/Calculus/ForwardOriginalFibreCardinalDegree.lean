import RequestProject.Faltings.Calculus.ForwardOriginalVerticalAffineIdeal
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Faltings 1984 forward §2: actual finite horizontal Cartier fibre and its arithmetic mass

Let E be the ORIGINAL DRR finite-flat effective relative Cartier divisor
on the projective arithmetic surface and v a genuine nonzero prime of O_K.
The preceding sweep constructed the actual geometric fibre W_v and its
canonical affine coordinate ring

  T_v = Γ(E.D, ⊤) ⊗[O_K] κ(v),
  Γ(W_v, ⊤) ≅ T_v.

The previous vertical-kernel sweep was LOCAL; this module records the
independent source-level TOTAL fibre-degree normalization

  #Γ(W_v, ⊤) = (#κ(v)) ^ (dim_{κ(v)} T_v).

Consequently the actual global arithmetic log cardinality is

  log #Γ(W_v, ⊤)
       = (dim_{κ(v)} T_v) * log #(O_K/v).

No residue-degree-one restriction is made. The dimension counts all
nonreduced fibre multiplicities at once, but this theorem does NOT
identify it with a sum of local intersection lengths. Such an identity
requires an Artinian-local decomposition and the original local
Cartier quotient comparison, which remain separate critical-path steps.

Reuses pinned Mathlib Module.natCard_eq_pow_finrank; no new general
cardinality lemma, unrelated zeta machinery or synthetic divisor model.
Source-only WIP pending pinned Lean compilation/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The source-specific affine fibre ring has the exact finite vector
space cardinality dictated by its dimension over the TRUE κ(v).
All Algebra/Module.Finite instances are constructed from the original
DRR finite divisor and the earlier finite-fibre proof. -/
theorem originalHorizontal_fibreTensor_card_eq_pow_finrank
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
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
      Algebra.TensorProduct.rightAlgebra
    Nat.card
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) =
      Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) ^
        Module.finrank
          ((Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))
          (Γ(E.D, ⊤) ⊗[𝓞 K]
            (Spec (CommRingCat.of (𝓞 K))).residueField
              (originalFiniteBasePrime v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Finite
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : Module.Finite
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank

/-- Source-specific LOGARITHMIC degree of the true special-fibre
coordinate algebra, normalized by the ORIGINAL finite base prime.
No artificial residue field cardinality equality is assumed. -/
theorem originalHorizontal_fibreTensor_logCard_eq_finrank_logNorm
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
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
      Algebra.TensorProduct.rightAlgebra
    Real.log
        (Nat.card (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) : ℝ) =
      (Module.finrank
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) : ℝ) *
      Real.log (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.rightAlgebra
  rw [originalHorizontal_fibreTensor_card_eq_pow_finrank C E v]
  rw [Nat.cast_pow, Real.log_pow, originalFinitePrime_schemeResidueCard v]

/-- The SAME log-cardinality formula now holds for GLOBAL SECTIONS
of the ACTUAL geometric fibre W_v, rather than just its affine
tensor model. The canonical Gamma/Spec isomorphism, constructed
earlier from the actual DRR geometry, transports Nat.card exactly. -/
theorem originalHorizontal_actualFibre_globalLogCard_eq_finrank_logNorm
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
    letI : Algebra
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
      Algebra.TensorProduct.rightAlgebra
    Real.log
      (Nat.card
        (Γ(originalHorizontalVerticalMeetingScheme C E
          (originalFiniteBasePrime v), ⊤)) : ℝ) =
      (Module.finrank
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v))
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) : ℝ) *
      Real.log (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  letI : Algebra
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
    Algebra.TensorProduct.rightAlgebra
  have hcard :
      Nat.card (Γ(originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v), ⊤)) =
        Nat.card (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)) :=
    Nat.card_congr
      (originalHorizontal_fibreGlobalTensorIso C E
        (originalFiniteBasePrime v)).commRingCatIsoToRingEquiv.toEquiv
  rw [hcard]
  exact originalHorizontal_fibreTensor_logCard_eq_finrank_logNorm C E v

end ArithCoh.Faltings.Calculus
