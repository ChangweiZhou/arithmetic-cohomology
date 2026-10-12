import RequestProject.Faltings.Calculus.ForwardFiniteFibreLocalLengthWeights
import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalDegreeSum

/-!
# Faltings 1984 forward §2: nonreduced global degree = sum(length × residue degree)

This is the numerical LOCAL-TO-GLOBAL algebra identity missing between
the already constructed Artinian fibre-product mass and the original
surface-intersection formulas. For the original DRR horizontal
Cartier divisor E and a nonzero base prime v, write
  F := kappa(v)
  T := Gamma(E) tensor_(O_K) F.

The precise equality is
  dim_F T =
    sum_(q : Spec T) length_(T_q)(T_q) * [kappa(q) : F].

The prior forward local product/decomposition handles the sum of
vector-space dimensions of T_q, and the new pinned-version
composition-series lemma converts each local dimension into
length times residue extension degree.

Unlike an equality for REDUCED finite fibres, this formula retains
nilpotent thickness and arbitrary nontrivial residue degrees.
It does not infer that the actual ORIGINAL SURFACE local quotient
has the same length: the ambient vertical-fibre hKernel geometry and
the quotient-to-fibre stalk equivalence must be kernel verified and
then used explicitly for that final identification.

Source-only Lean proof candidate. No compilation or kernel check
receipt is available in this environment.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory IsLocalRing
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Any finite (possibly nonreduced) commutative F-algebra A has
true total F-degree equal to the sum of its local Artinian lengths,
each multiplied by the ACTUAL residue extension degree. -/
theorem finiteFieldAlgebra_finrank_eq_sum_localLengthWeighted
    (F A : Type*) [Field F] [Finite F]
    [CommRing A] [Algebra F A] [Finite A] :
    letI : IsArtinianRing A := isArtinian_of_finite
    letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
    (Module.finrank F A : ℕ∞) =
      ∑ q : PrimeSpectrum A,
        Module.length
          (Localization.AtPrime q.asIdeal)
          (Localization.AtPrime q.asIdeal) *
        (Module.finrank F
          (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) := by
  classical
  letI : IsArtinianRing A := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  dsimp only
  have hNat := finiteFieldAlgebra_finrank_eq_sum_local F A
  have hCast :
      (Module.finrank F A : ℕ∞) =
        ∑ q : PrimeSpectrum A,
          (finiteAlgebra_localFinrank F A q : ℕ∞) := by
    simpa only [Nat.cast_sum] using
      congrArg (fun n : ℕ => (n : ℕ∞)) hNat
  calc
    (Module.finrank F A : ℕ∞) =
        ∑ q : PrimeSpectrum A,
          (finiteAlgebra_localFinrank F A q : ℕ∞) := hCast
    _ = ∑ q : PrimeSpectrum A,
          Module.length
            (Localization.AtPrime q.asIdeal)
            (Localization.AtPrime q.asIdeal) *
          (Module.finrank F
            (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) := by
      apply Finset.sum_congr rfl
      intro q _
      exact finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank
        F A q

/-- The degree formula specialized to the ORIGINAL genuine
finite-place horizontal Cartier fibre, with all algebra
structures and finiteness derived from the original DRR geometry.
No abstract local intersection pairing appears as an input. -/
theorem originalHorizontal_fibreTensor_finrank_eq_sum_localLengthWeighted
    {K : Type*} [Field K] [NumberField K]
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
      (PrimeSpectrum
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))) := Fintype.ofFinite _
    (Module.finrank
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) : ℕ∞) =
      ∑ q : PrimeSpectrum
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)),
        Module.length
          (Localization.AtPrime q.asIdeal)
          (Localization.AtPrime q.asIdeal) *
        (Module.finrank
          ((Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))
          (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) := by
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
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    originalFinitePrime_schemeResidueFinite v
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
      (PrimeSpectrum
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v))) := Fintype.ofFinite _
  dsimp only
  exact finiteFieldAlgebra_finrank_eq_sum_localLengthWeighted
    ((Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v))
    (Γ(E.D, ⊤) ⊗[𝓞 K]
      (Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v))

end ArithCoh.Faltings.Calculus
