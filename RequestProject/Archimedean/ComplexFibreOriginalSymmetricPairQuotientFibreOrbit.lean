import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPrimeFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientSurjective
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# ORIGINAL affine-curve ordered-pair quotient: real SCHEME-POINT orbit fibres

Reverse step from arbitrary NONAFFINE scheme quotient universality:
the preceding iteration proves that primes of A_U above the same prime
of S_U=A_U^swap differ by at most the original ring involution.

Now apply that prime-ideal theorem to the SAME actual finite quotient map
q_U:B_U=U×_ℂU→Q_U=Spec S_U, not a substitute polynomial chart.
The real B_U.isoSpec identifies ALL SCHEME POINTS with prime ideals of
A_U; Scheme.isoSpec_hom_naturality identifies the real geometric chart
swap τ_U with exactly the involution of that coordinate ring.

Conclusion:
   q_U(x)=q_U(y)  ⇒  x=y OR x=τ_U(y).
This handles generic/nonclosed points and nilpotent scheme structure at
the level of the underlying points. It also proves that any true original
swap-invariant open of B_U is q_U-saturated.

The next separate step transports this equality through the actual
cartesian quotient-chart squares and proves GLOBAL saturation. A prime
orbit statement by itself does NOT yield a sheaf-theoretic coequalizer.

All proofs are source-only U, not Lean/Lake/CI/kernel checked.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The ORIGINAL affine-scheme comparison B_U≅Spec Γ(B_U) intertwines
the ACTUAL geometric swap τ_U and its actual affine-section ring swap.
This is a statement on ALL scheme points, not chosen complex points. -/
theorem complexFibreOriginalSymmetricOrderedChart_isoSpec_swap_point
    (x : complexFibreOriginalSymmetricOrderedChart C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricOrderedChart C σ U).isoSpec.hom
      (complexFibreOriginalSymmetricOrderedChartSwap C σ U x) =
    PrimeSpectrum.comap
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U).toRingHom
      ((complexFibreOriginalSymmetricOrderedChart C σ U).isoSpec.hom x) := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  have hnat := Scheme.isoSpec_hom_naturality τ
  have hx := congrArg
    (fun f : B ⟶ Spec Γ(B, ⊤) => f x) hnat
  have hring : τ.appTop.hom = τA.toRingHom := by
    apply RingHom.ext
    intro a
    rfl
  simpa only [Scheme.Hom.comp_apply, Spec.map_apply, hring] using hx.symm

/-- Exact orbit classification for the ORIGINAL U×U→Spec(A_U^swap)
scheme morphism q_U. The proof uses original Spec coordinates AND the
actual geometric swap rather than a formal quadratic model. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_fibreOrbit
    (x y : complexFibreOriginalSymmetricOrderedChart C σ U)
    (hxy :
      letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      complexFibreOriginalSymmetricPairQuotientChart C σ U x =
      complexFibreOriginalSymmetricPairQuotientChart C σ U y) :
    x = y ∨ x = complexFibreOriginalSymmetricOrderedChartSwap C σ U y := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τA := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let S := originalInvolutiveFixedSubalgebra τA
  let ι : CommRingCat.of S ⟶ CommRingCat.of Γ(B, ⊤) :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  have hspec :
      PrimeSpectrum.comap (Subalgebra.val S).toRingHom
        (B.isoSpec.hom x) =
      PrimeSpectrum.comap (Subalgebra.val S).toRingHom
        (B.isoSpec.hom y) := by
    have h := hxy
    change (B.isoSpec.hom ≫ Spec.map ι) x =
      (B.isoSpec.hom ≫ Spec.map ι) y at h
    simpa only [Scheme.Hom.comp_apply, Spec.map_apply] using h
  have hbij : Function.Injective B.isoSpec.hom := by
    intro a b hab
    have hh := congrArg B.isoSpec.inv hab
    simpa only [← Scheme.Hom.comp_apply,
      B.isoSpec.hom_inv_id, Scheme.Hom.id_apply] using hh
  rcases originalInvolutiveFixedSubalgebra_primeSpectrum_fibre_orbit
      τA (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)
      (B.isoSpec.hom x) (B.isoSpec.hom y) hspec with h | h
  · exact Or.inl (hbij h)
  · right
    apply hbij
    calc
      B.isoSpec.hom x =
          PrimeSpectrum.comap τA.toRingHom (B.isoSpec.hom y) := h
      _ = B.isoSpec.hom
          (complexFibreOriginalSymmetricOrderedChartSwap C σ U y) :=
        (complexFibreOriginalSymmetricOrderedChart_isoSpec_swap_point
          C σ U y).symm

/-- A swap-INVARIANT original Zariski open of the actual affine product
B_U is saturated under the TRUE q_U: no other scheme-point sheets can
occur in the fibre. This is stronger than invariance under the swap. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_invariantOpen_saturated
    (O : (complexFibreOriginalSymmetricOrderedChart C σ U).Opens)
    (hO : complexFibreOriginalSymmetricOrderedChartSwap C σ U ⁻¹ᵁ O = O) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let q := complexFibreOriginalSymmetricPairQuotientChart C σ U
    q ⁻¹' (q '' (O : Set (complexFibreOriginalSymmetricOrderedChart C σ U))) =
       (O : Set (complexFibreOriginalSymmetricOrderedChart C σ U)) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let q := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, hyO, hqy⟩
    rcases complexFibreOriginalSymmetricPairQuotientChart_fibreOrbit
      C σ U x y hqy.symm with h | h
    · simpa only [h] using hyO
    · rw [h]
      have hmem : y ∈ τ ⁻¹ᵁ O := by
        rw [hO]
        exact hyO
      exact hmem
  · intro hx
    exact ⟨x, hx, rfl⟩

end ArithCoh.Archimedean
