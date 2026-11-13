import RequestProject.Archimedean.ComplexFibreOriginalSymmetricFiniteOrbitAvoidance
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Ideal.Basic

/-!
# A TRUE invariant principal cover of each ORIGINAL swap-invariant affine open

This module completes the precise missing geometric end of S2b-B2.

On an actual original affine product chart B_U=U×_C U, let
  A=Γ(B_U,O),   τ:B_U→B_U,
and let O⊆B_U be an ACTUAL Zariski open satisfying
  τ^{-1}(O)=O.

Define the genuine ideal of regular functions supported IN O,
in the basic-open sense:
  J(O)={ a∈A : D(a)⊆O }.
The actual scheme basicOpen addition/product laws prove this
is an IDEAL without any Noetherian, reduced or domain premise.

Since τ^{-1}(O)=O, the original scheme pullback of regular
sections preserves J(O). For every genuine SCHEME POINT p∈O,
pinned IsAffineOpen.exists_basicOpen_le yields f∈J(O) with
p∈D(f), so J(O) is not contained in the prime ideal
P_p ⊂ Γ(B_U,O) of that actual scheme point.

The iteration-26 two-prime orbit-avoidance theorem yields
a true n∈A^τ with n∈J(O) and n∉P_p. Hence
  p∈D(n) ⊆ O,
where D(n) is an actual swap-stable principal affine open.

Thus O is the UNION of the TRUE original invariant norm-basic
opens it contains. This is a *source-level mathematical*
cover theorem, not the missing descent isomorphism between
quotient structure sheaves on overlaps.

No Lean, Lake or CI. All declarations are U, unvalidated.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u

/-- The actual ideal of GLOBAL regular functions whose genuine
principal Zariski opens are contained in a specified open O. -/
def originalAffineOpenBasicIdeal (X : Scheme) (O : X.Opens) :
    Ideal Γ(X, ⊤) where
  carrier := {a | X.basicOpen a ≤ O}
  zero_mem' := by
    change X.basicOpen (0 : Γ(X, ⊤)) ≤ O
    rw [Scheme.basicOpen_zero]
    exact bot_le
  add_mem' := by
    intro a b ha hb
    exact (X.basicOpen_add_le a b).trans (sup_le ha hb)
  smul_mem' := by
    intro a b hb
    change X.basicOpen (a * b) ≤ O
    rw [Scheme.basicOpen_mul]
    exact inf_le_right.trans hb

/-- An actual curve-product chart's original factor-swap
preserves the regular-section ideal J(O) whenever O is a
TRUE scheme-open invariant under that same factor swap. -/
theorem complexFibreOriginalSymmetricOpenBasicIdeal_swap
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (U : (complexFibre C σ).affineOpens)
    (O : (complexFibreOriginalSymmetricOrderedChart C σ U).Opens)
    (hO : complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ O = O) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ∀ a ∈ originalAffineOpenBasicIdeal
      (complexFibreOriginalSymmetricOrderedChart C σ U) O,
      complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U a ∈
        originalAffineOpenBasicIdeal
          (complexFibreOriginalSymmetricOrderedChart C σ U) O := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  intro a ha
  change B.basicOpen
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U a) ≤ O
  have hpre : τ ⁻¹ᵁ B.basicOpen a =
      B.basicOpen (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U a) := by
    rw [Scheme.preimage_basicOpen_top]
    rfl
  rw [← hpre, ← hO]
  exact τ.preimage_mono ha

/-- The original basic-open ideal J(O) is not contained in
the actual prime ideal P_p corresponding to any scheme
point p inside O. This uses a genuine affine basic-open
neighborhood, not an invented evaluation function. -/
theorem originalAffineOpenBasicIdeal_not_le_pointPrime
    {X : Scheme} [IsAffine X] (O : X.Opens)
    (p : X) (hp : p ∈ O) :
    ¬ originalAffineOpenBasicIdeal X O ≤
      (X.isoSpec.hom p).asIdeal := by
  intro hle
  obtain ⟨a, hbasic, hmem⟩ :=
    (isAffineOpen_top X).exists_basicOpen_le
      (V := O) (⟨p,hp⟩ : O) (by trivial)
  have haJ : a ∈ originalAffineOpenBasicIdeal X O := hbasic
  have haP : a ∉ (X.isoSpec.hom p).asIdeal := by
    intro h
    have hSpec : X.isoSpec.hom p ∈ PrimeSpectrum.basicOpen a := by
      have hpre :
          p ∈ X.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
        rw [Scheme.map_PrimeSpectrum_basicOpen_of_affine X a]
        exact hmem
      exact hpre
    exact (PrimeSpectrum.mem_basicOpen a (X.isoSpec.hom p)).mp hSpec h
  exact haP (hle haJ)

/-- Every SCHEME POINT of an original swap-invariant open
O⊆B_U has a genuine swap-stable PRINCIPAL affine
neighborhood cut out by a fixed section n∈Γ(B_U,O)^τ.

This is the actual finite-orbit avoidance → scheme-open
bridge, including nonclosed points and nilpotents. -/
theorem complexFibreOriginalSymmetricInvariantOpen_exists_fixedBasic
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (U : (complexFibre C σ).affineOpens)
    (O : (complexFibreOriginalSymmetricOrderedChart C σ U).Opens)
    (hO : complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ O = O)
    (p : complexFibreOriginalSymmetricOrderedChart C σ U)
    (hp : p ∈ O) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ∃ n : originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U),
      p ∈ (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
            (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) ∧
      (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
            (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) ≤ O := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let J := originalAffineOpenBasicIdeal B O
  let P : Ideal Γ(B, ⊤) := (B.isoSpec.hom p).asIdeal
  have hpprime : P.IsPrime := (B.isoSpec.hom p).isPrime
  have hstable : ∀ a ∈ J, τ a ∈ J :=
    complexFibreOriginalSymmetricOpenBasicIdeal_swap C σ U O hO
  have havoid : ¬ J ≤ P :=
    originalAffineOpenBasicIdeal_not_le_pointPrime O p hp
  obtain ⟨n, hnJ, hnP⟩ :=
    originalInvolutiveStableIdeal_exists_fixedNorm τ
      (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)
      J P hstable hpprime havoid
  refine ⟨n, ?_, hnJ⟩
  have hSpec : B.isoSpec.hom p ∈ PrimeSpectrum.basicOpen
      (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    (PrimeSpectrum.mem_basicOpen _ _).mpr hnP
  have hPre :
      p ∈ B.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen
        (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) := hSpec
  rwa [Scheme.map_PrimeSpectrum_basicOpen_of_affine B _] at hPre

/-- The ORIGINAL swap-stable scheme open O is literally the
union of its genuine invariant-principal affine subopens.

This is a full original SCHEME ZARISKI open cover, not
a pointwise analytic cover and not yet quotient-sheaf descent. -/
theorem complexFibreOriginalSymmetricInvariantOpen_fixedBasic_cover
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (U : (complexFibre C σ).affineOpens)
    (O : (complexFibreOriginalSymmetricOrderedChart C σ U).Opens)
    (hO : complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ O = O) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    O =
      ⨆ (n : originalInvolutiveFixedSubalgebra
          (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U))
        (_hn : (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
          (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) ≤ O),
        (complexFibreOriginalSymmetricOrderedChart C σ U).basicOpen
          (n : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  apply le_antisymm
  · intro p hp
    obtain ⟨n, hnmem, hnle⟩ :=
      complexFibreOriginalSymmetricInvariantOpen_exists_fixedBasic
        C σ U O hO p hp
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨n, TopologicalSpace.Opens.mem_iSup.mpr ⟨hnle, hnmem⟩⟩
  · refine iSup_le fun n => iSup_le fun hnle => hnle

end ArithCoh.Archimedean
