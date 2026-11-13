import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientSurjective
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantOpenCover
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedChartOpen

/-!
# TRUE norm-WITNESSED affine neighborhoods of an original stable open

The global quotient transition t_UV:Q_U→Q_V will be an open
immersion only after its actual source Q_U is covered by
restrictions on which the target t_n is an isomorphism.
Iteration 45 proves local iso for explicit ORBIT NORMS
n=v τ(v) (not for an arbitrary invariant coefficient n).

For the original genuine nested open immersion r_UV:B_U→B_V,
we prove its exact scheme-open image O is stable under the
REAL original factor swap τ_V, by the true equivariant
scheme equation and involutivity of τ_V.

We strengthen the finite-orbit avoidance lemma from iteration
26 to return the actual witness v∈Γ(B_V,O) and not just the
fixed norm n. The two-prime ideal avoidance picks v outside
P and τ^{-1}P inside the genuine ideal of functions whose
principal opens lie in O. Then n=v τ(v) is fixed, lies in
that ideal, and is outside P by primality.

Consequently every ACTUAL scheme point p∈O has an original
norm-principal affine neighborhood D(v τ(v))⊆O, using the
SAME norm construction and scheme restriction from
the preceding Faltings sources. Unlike an arbitrary
invariant-basic-open cover, this witness directly supplies
the denominator accepted by iteration 45's target local iso.

No assumption of genus zero, a field of points, reducedness
or half the trace is made. No Lean/Lake/CI; source candidate U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v

/-- Two-prime avoidance returns the ACTUAL section a whose
ORBIT NORM avoids a prime, not merely the resulting element
of the fixed subalgebra. This is essential for the original
norm-principal target quotient cover, whose local iso lemma
is formulated using exactly the original orbit-norm witness. -/
theorem originalInvolutiveStableIdeal_exists_normWitness
    {k : Type u} {A : Type v} [CommRing k]
    [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) (hτ : ∀ a, τ (τ a) = a)
    (J P : Ideal A)
    (hstable : ∀ a ∈ J, τ a ∈ J)
    (hP : P.IsPrime) (hJP : ¬ J ≤ P) :
    ∃ a : A, a * τ a ∈ J ∧ a * τ a ∉ P := by
  let Q : Ideal A := P.comap τ.toRingHom
  have hJQ : ¬ J ≤ Q :=
    originalInvolutiveStableIdeal_not_le_comap τ hτ J P hstable hJP
  obtain ⟨a, haJ, haP, haQ⟩ :=
    originalIdeal_exists_mem_notMem_two J P Q hJP hJQ
  have hτaP : τ a ∉ P := by
    intro h
    exact haQ (show a ∈ Q from h)
  refine ⟨a, J.mul_mem_right (τ a) haJ, ?_⟩
  intro hnP
  rcases hP.mul_mem hnP with hpa | hpτa
  · exact haP hpa
  · exact hτaP hpτa

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL range of an original nested pair-chart open
immersion B_U→B_V is a true open preserved by the TRUE
original factor-exchange scheme involution τ_V.

The calculation is on ALL scheme points (not just ℂ-points)
and follows from the literal r_UV≫τ_V=τ_U≫r_UV
plus the original involutivity τ_V²=id. -/
theorem complexFibreOriginalSymmetricNestedChartRange_swap_fixed
    {U V : (complexFibre C σ).affineOpens}
    (hUV : U.1 ≤ V.1) :
    let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
    (complexFibreOriginalSymmetricOrderedChartSwap C σ V) ⁻¹ᵁ
      r.opensRange = r.opensRange := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τV := complexFibreOriginalSymmetricOrderedChartSwap C σ V
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  have hswap := complexFibreOriginalSymmetricOrderedChartRestrict_swap C σ hUV
  have hinv := complexFibreOriginalSymmetricOrderedChartSwap_involutive C σ V
  have hpoint (x : complexFibreOriginalSymmetricOrderedChart C σ U) :
      τV (r x) = r (τU x) := by
    have h := congrArg
      (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricOrderedChart C σ V => f x) hswap
    simpa only [Scheme.Hom.comp_apply] using h
  apply TopologicalSpace.Opens.ext
  intro y
  constructor
  · intro hy
    have hy' : τV y ∈ r.opensRange := hy
    obtain ⟨x, hx⟩ := (Scheme.Hom.mem_opensRange).mp hy'
    refine (Scheme.Hom.mem_opensRange).mpr ⟨τU x, ?_⟩
    calc
      r (τU x) = τV (r x) := (hpoint x).symm
      _ = τV (τV y) := by rw [hx]
      _ = y := by
        have h := congrArg
          (fun f : complexFibreOriginalSymmetricOrderedChart C σ V ⟶
            complexFibreOriginalSymmetricOrderedChart C σ V => f y) hinv
        simpa only [Scheme.Hom.comp_apply, Scheme.Hom.id_apply] using h
  · intro hy
    obtain ⟨x, hx⟩ := (Scheme.Hom.mem_opensRange).mp hy
    change τV y ∈ r.opensRange
    rw [← hx]
    exact (Scheme.Hom.mem_opensRange).mpr ⟨τU x, hpoint x |>.symm⟩

/-- For EVERY actual point p of a TRUE swap-stable open
O⊆B_V, an ACTUAL ORIGINAL REGULAR SECTION v exists such that
p∈D(NτV(v))⊆O. The witness is the very same v required
by the quotient-norm local-isomorphism lemma.

The proof uses original affine prime detection, the
true invariant basic-open ideal, and ordinary two-prime
avoidance, not an abstract choice of quotient coordinates. -/
theorem complexFibreOriginalSymmetricInvariantOpen_exists_normWitness
    (V : (complexFibre C σ).affineOpens)
    (O : (complexFibreOriginalSymmetricOrderedChart C σ V).Opens)
    (hO :
      complexFibreOriginalSymmetricOrderedChartSwap C σ V ⁻¹ᵁ O = O)
    (p : complexFibreOriginalSymmetricOrderedChart C σ V)
    (hp : p ∈ O) :
    ∃ v : complexFibreOriginalSymmetricOrderedChartRing C σ V,
      p ∈ complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ∧
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤ O := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ V
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  let τ := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V
  let J := originalAffineOpenBasicIdeal B O
  let P : Ideal Γ(B, ⊤) := (B.isoSpec.hom p).asIdeal
  have hprime : P.IsPrime := (B.isoSpec.hom p).isPrime
  have hstable : ∀ a ∈ J, τ a ∈ J :=
    complexFibreOriginalSymmetricOpenBasicIdeal_swap C σ V O hO
  have havoid : ¬ J ≤ P :=
    originalAffineOpenBasicIdeal_not_le_pointPrime O p hp
  obtain ⟨v, hvJ, hvP⟩ :=
    originalInvolutiveStableIdeal_exists_normWitness
      τ (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ V)
      J P hstable hprime havoid
  have hn : (complexFibreOriginalSymmetricChartOrbitNorm C σ V v :
      complexFibreOriginalSymmetricOrderedChartRing C σ V) = v * τ v :=
    complexFibreOriginalSymmetricChartOrbitNorm_coe C σ V v
  refine ⟨v, ?_, ?_⟩
  · have hpSpec :
        B.isoSpec.hom p ∈ PrimeSpectrum.basicOpen (v * τ v) :=
      (PrimeSpectrum.mem_basicOpen _ _).mpr hvP
    have hpPullback :
        p ∈ B.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (v * τ v) :=
      hpSpec
    rw [Scheme.map_PrimeSpectrum_basicOpen_of_affine B _] at hpPullback
    simpa [complexFibreOriginalSymmetricChartOrbitNormOpen, hn] using hpPullback
  · change B.basicOpen
      (complexFibreOriginalSymmetricChartOrbitNorm C σ V v :
        complexFibreOriginalSymmetricOrderedChartRing C σ V) ≤ O
    rw [hn]
    exact hvJ

end ArithCoh.Archimedean
